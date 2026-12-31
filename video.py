"""
Two Seats - private "watch together" calls. Keep this file next to index.html.

Install :  pip install fastapi "uvicorn[standard]"
Run     :  python video.py            ->  http://localhost:8000
Online  :  must be served over HTTPS (Render, Railway, or a VPS with Caddy/nginx).
           Browsers block encryption and the microphone on plain http, except on localhost.
           Run ONE process only: rooms live in this process's memory.

What this server can and cannot see
  Never receives : the password, the secret part of the link, any encryption key,
                   the video, its file name, pasted links, people's names, or voice.
  Does see       : IP addresses, how big the encrypted video is, and when people connect.

How it works
  Video  : the browser cuts the file into 1 MB pieces and encrypts each one (AES-256-GCM).
           The pieces are stored here in a temporary SQLite file, one file per video,
           which is deleted when the call ends or 30 minutes after the upload.
  Links  : YouTube plays in YouTube's own player. Other video links are downloaded by the
           browser and encrypted like a file, or played from their site if it blocks that.
  Voice  : WebRTC, directly between the browsers.
  Links, play/pause/seek, call setup : encrypted messages this server only passes along.
"""
import asyncio
import hashlib
import hmac
import json
import os
import re
import secrets
import sqlite3
import threading
import time
from contextlib import asynccontextmanager
from pathlib import Path
from urllib.parse import urlsplit

from fastapi import FastAPI, HTTPException, Request, WebSocket, WebSocketDisconnect
from fastapi.responses import HTMLResponse, JSONResponse, Response

# ------------------------------------------------------------------ settings
VIDEO_MINUTES = 30            # an uploaded video is deleted after this long
MAX_PEOPLE = 2                # never more than two people in a room
CHAT = False                  # True brings the text chat back
MAX_VIDEO_MB = 2048           # biggest single video
MAX_TOTAL_MB = 8192           # disk space for all rooms together
MAX_ROOMS = 300
WAIT_FOR_GUEST_SECONDS = 600  # nobody connected, guest never came: delete room
SEAT_HELD_SECONDS = 60        # a disconnected person's seat is kept for them this long
HOST_AWAY_SECONDS = 60        # creator disconnected and did not return: delete the video
EMPTY_ROOM_SECONDS = 60       # everybody disconnected: delete room
STALLED_UPLOAD_SECONDS = 90   # upload stopped halfway: delete the pieces
ROOM_MAX_HOURS = 12
WRONG_PASSWORD_LIMIT = 8      # then the room refuses new people for a while
LOCK_SECONDS = 300

# STUN helps two browsers find each other. On many mobile networks voice also needs
# a TURN server. TURN only forwards encrypted voice, it cannot listen. Example:
#   {"urls": "turn:turn.example.com:3478", "username": "user", "credential": "pass"}
ICE_SERVERS = json.loads(os.getenv("ICE_SERVERS") or "null") or [
    {"urls": ["stun:stun.l.google.com:19302", "stun:stun.cloudflare.com:3478"]},
]

CHUNK = 1024 * 1024           # must match index.html
TAG = 16                      # AES-GCM adds 16 bytes to every piece
BASE = Path(__file__).resolve().parent
DATA = BASE / "room_data"

ID_RE = re.compile(r"^[A-Za-z0-9_-]{22}$")
AUTH_RE = re.compile(r"^[0-9a-f]{64}$")


# ------------------------------------------------------------------ storage
class VideoStore:
    """One temporary SQLite file holding the encrypted pieces of one video."""

    def __init__(self, video_id: str):
        self.path = DATA / f"{video_id}.sqlite3"
        self.lock = threading.Lock()
        self.db = sqlite3.connect(self.path, check_same_thread=False, isolation_level=None)
        # Nothing here needs to survive a crash, so no journal files are left behind.
        self.db.execute("PRAGMA journal_mode=MEMORY")
        self.db.execute("PRAGMA synchronous=OFF")
        self.db.execute("CREATE TABLE chunk (i INTEGER PRIMARY KEY, data BLOB NOT NULL)")

    def put(self, i: int, data: bytes):
        with self.lock:
            if self.db is None:
                raise KeyError
            self.db.execute("INSERT OR REPLACE INTO chunk VALUES (?, ?)", (i, data))

    def get(self, i: int):
        with self.lock:
            if self.db is None:
                raise KeyError
            row = self.db.execute("SELECT data FROM chunk WHERE i = ?", (i,)).fetchone()
            return row[0] if row else None

    def delete(self):
        with self.lock:
            if self.db is not None:
                self.db.close()
                self.db = None
            self.path.unlink(missing_ok=True)


class Video:
    def __init__(self, vid, uploader, size, meta):
        self.id, self.uploader, self.size, self.meta = vid, uploader, size, meta
        self.chunks = (size + CHUNK - 1) // CHUNK
        self.have = set()
        self.store = VideoStore(vid)
        self.touched = time.time()
        self.expires = self.touched + VIDEO_MINUTES * 60

    @property
    def complete(self):
        return len(self.have) == self.chunks

    def public(self):
        return {"id": self.id, "size": self.size, "chunks": self.chunks, "meta": self.meta,
                "uploader": self.uploader, "complete": self.complete,
                "expires": int(self.expires * 1000)}


class Member:
    def __init__(self):
        self.id = secrets.token_hex(6)
        self.token = secrets.token_urlsafe(32)
        self.host = False         # only the creator may end the call
        self.ws = None
        self.seen = time.time()
        self.lock = asyncio.Lock()
        self.budget, self.budget_at = 200.0, time.time()

    async def send(self, msg: dict):
        ws = self.ws
        if ws is None:
            return
        try:
            async with self.lock:
                await asyncio.wait_for(ws.send_text(json.dumps(msg)), 10)
        except Exception:
            pass

    def allowed(self):
        """Simple flood limit: bursts of 200 messages, 40 per second after that."""
        now = time.time()
        self.budget = min(200.0, self.budget + (now - self.budget_at) * 40)
        self.budget_at = now
        self.budget -= 1
        return self.budget >= 0


class Room:
    def __init__(self, rid, auth):
        self.id = rid
        self.auth_hash = hashlib.sha256(auth.encode()).digest()
        self.host_key = secrets.token_urlsafe(24)
        self.members: dict[str, Member] = {}
        self.video: Video | None = None
        self.created = self.last_active = time.time()
        self.had_guest = False
        self.host_left = None     # when the creator lost connection
        self.wrong, self.locked_until = 0, 0.0

    def online(self):
        return [m for m in self.members.values() if m.ws is not None]

    def host_info(self):
        host = next((m for m in self.members.values() if m.host and m.ws), None)
        until = int((self.host_left + HOST_AWAY_SECONDS) * 1000) if self.host_left else 0
        return {"host": host.id if host else "", "host_until": until}

    def add_member(self):
        now = time.time()
        # A seat stays reserved while its person is connected or only just dropped out, so nobody
        # can slip in during a reload. The creator's seat is always kept.
        for token, m in list(self.members.items()):
            if m.ws is None and not m.host and now - m.seen > SEAT_HELD_SECONDS:
                del self.members[token]
        if len(self.members) >= MAX_PEOPLE:
            raise Refused("full")
        m = Member()
        self.members[m.token] = m
        return m

    async def broadcast(self, msg, skip=None):
        await asyncio.gather(*(m.send(msg) for m in self.online() if m is not skip))


rooms: dict[str, Room] = {}


async def drop_video(room: Room, reason: str | None):
    video, room.video = room.video, None
    if video:
        await asyncio.to_thread(video.store.delete)
        if reason:
            await room.broadcast({"type": "video_gone", "id": video.id, "reason": reason})


async def destroy(room: Room, reason: str):
    rooms.pop(room.id, None)
    await drop_video(room, None)
    people = room.online()
    await room.broadcast({"type": "ended", "reason": reason})
    for m in people:
        ws, m.ws = m.ws, None
        try:
            await ws.close(4410)
        except Exception:
            pass


async def janitor():
    while True:
        await asyncio.sleep(2)
        now = time.time()
        for room in list(rooms.values()):
            try:
                if room.online():
                    room.last_active = now
                limit = EMPTY_ROOM_SECONDS if room.had_guest else WAIT_FOR_GUEST_SECONDS
                if now - room.last_active > limit:
                    await destroy(room, "empty")
                    continue
                if now - room.created > ROOM_MAX_HOURS * 3600:
                    await destroy(room, "too_old")
                    continue
                # Before a guest ever joined, nobody could be watching, so there is no hurry:
                # on phones the creator disconnects while sending the link in another app.
                if room.host_left and room.had_guest and now - room.host_left > HOST_AWAY_SECONDS:
                    room.host_left = None
                    await drop_video(room, None)
                    await room.broadcast({"type": "host_gone"})
                v = room.video
                if v and now > v.expires:
                    await drop_video(room, "expired")
                elif v and not v.complete and now - v.touched > STALLED_UPLOAD_SECONDS:
                    await drop_video(room, "upload_stopped")
            except Exception as e:  # one bad room must never stop the clean-up
                print("clean-up error:", type(e).__name__)


def wipe_disk():
    DATA.mkdir(exist_ok=True)
    for f in DATA.glob("*.sqlite3*"):
        f.unlink(missing_ok=True)


@asynccontextmanager
async def lifespan(_):
    wipe_disk()  # anything left over from a crash belongs to rooms that no longer exist
    task = asyncio.create_task(janitor())
    yield
    task.cancel()
    for room in list(rooms.values()):
        await destroy(room, "server_stopped")
    wipe_disk()


class Refused(Exception):
    """An expected "no". Sent as a normal answer so browsers do not log it in the console."""


app = FastAPI(lifespan=lifespan, docs_url=None, redoc_url=None, openapi_url=None)


@app.exception_handler(Refused)
async def refused(_, e: Refused):
    return JSONResponse({"error": str(e)})


# ------------------------------------------------------------------ helpers
def same_origin(headers) -> bool:
    origin = headers.get("origin")
    return origin is None or urlsplit(origin).netloc == headers.get("host")


@app.middleware("http")
async def secure(request: Request, call_next):
    if request.method != "GET" and not same_origin(request.headers):
        return JSONResponse({"detail": "wrong_origin"}, 403)
    res = await call_next(request)
    res.headers["X-Content-Type-Options"] = "nosniff"
    res.headers["Referrer-Policy"] = "no-referrer"
    res.headers["X-Frame-Options"] = "DENY"
    res.headers["Cross-Origin-Opener-Policy"] = "same-origin"
    res.headers["Cache-Control"] = "no-store"
    # The browser itself refuses the camera and screen capture on this site, always,
    # even if someone had allowed them. Only the microphone can be asked for.
    res.headers["Permissions-Policy"] = (
        "camera=(), microphone=(self), display-capture=(), geolocation=()")
    if request.headers.get("x-forwarded-proto") == "https":
        res.headers["Strict-Transport-Security"] = "max-age=31536000"
    return res


async def read_json(request: Request) -> dict:
    raw = await read_limited(request, 20_000)
    try:
        body = json.loads(raw)
        assert isinstance(body, dict)
        return body
    except Exception:
        raise HTTPException(400, "bad_request")


async def read_limited(request: Request, limit: int) -> bytes:
    buf = bytearray()
    async for part in request.stream():
        buf += part
        if len(buf) > limit:
            raise HTTPException(413, "too_big")
    return bytes(buf)


def find_room(rid: str) -> Room:
    room = rooms.get(rid)
    if room is None:
        raise HTTPException(404, "no_room")
    return room


def find_member(room: Room, request: Request) -> Member:
    token = request.headers.get("authorization", "").removeprefix("Bearer ")
    m = room.members.get(token)
    if m is None:
        raise HTTPException(401, "not_in_room")
    return m


# ------------------------------------------------------------------ pages
@app.get("/")
async def page(request: Request):
    nonce = secrets.token_urlsafe(16)
    html = (BASE / "index.html").read_text("utf-8").replace("__NONCE__", nonce)
    host = request.headers.get("host", "")
    csp = (
        f"default-src 'none'; script-src 'nonce-{nonce}'; style-src 'nonce-{nonce}'; "
        # https: lets the browser itself load a pasted video link; frame-src is only YouTube's player
        f"connect-src 'self' ws://{host} wss://{host} https:; "
        "img-src 'self' data:; media-src 'self' blob: https:; worker-src 'self'; "
        "frame-src https://www.youtube-nocookie.com; "
        "base-uri 'none'; form-action 'none'; frame-ancestors 'none'"
    )
    return HTMLResponse(html, headers={"Content-Security-Policy": csp})


# The player asks for /media/<video id>. This small script catches the request inside
# the browser and gets the decrypted bytes from the open page, so it never reaches us.
SERVICE_WORKER = """
self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', e => e.waitUntil(self.clients.claim()));
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (u.origin === self.location.origin && u.pathname.startsWith('/media/'))
    e.respondWith(serve(e, u.pathname.slice(7)));
});
async function serve(e, id) {
  const range = e.request.headers.get('range') || 'bytes=0-';
  let page = e.clientId && await self.clients.get(e.clientId);
  const pages = page ? [page] : await self.clients.matchAll({ type: 'window' });
  if (!pages.length) return new Response(null, { status: 404 });
  const r = await new Promise(done => {
    for (const p of pages) {
      const ch = new MessageChannel();
      ch.port1.onmessage = m => done(m.data);
      p.postMessage({ t: 'range', id, range }, [ch.port2]);
    }
    setTimeout(() => done({ status: 504 }), 240000);
  });
  return new Response(r.body || null, { status: r.status, headers: r.headers || {} });
}
"""


@app.get("/sw.js")
async def service_worker():
    return Response(SERVICE_WORKER, media_type="text/javascript")


@app.get("/media/{_:path}")
async def media(_: str):
    raise HTTPException(404, "handled_in_browser")


@app.get("/favicon.ico")
async def favicon():
    return Response(status_code=204)


@app.get("/api/config")
async def config():
    return {"ice": ICE_SERVERS, "people": MAX_PEOPLE, "minutes": VIDEO_MINUTES,
            "max_mb": MAX_VIDEO_MB, "chat": CHAT}


# ------------------------------------------------------------------ rooms
@app.post("/api/rooms")
async def create_room(request: Request):
    body = await read_json(request)
    rid, auth = str(body.get("room", "")), str(body.get("auth", ""))
    if not ID_RE.match(rid) or not AUTH_RE.match(auth):
        raise HTTPException(400, "bad_request")
    if rid in rooms:
        raise HTTPException(409, "exists")
    if len(rooms) >= MAX_ROOMS:
        raise Refused("busy")
    room = rooms[rid] = Room(rid, auth)
    m = room.add_member()
    m.host = True
    return {"id": m.id, "token": m.token, "host": True, "host_key": room.host_key}


@app.post("/api/rooms/{rid}/join")
async def join_room(rid: str, request: Request):
    body = await read_json(request)
    room = rooms.get(rid)
    if room is None:
        raise Refused("no_room")
    now = time.time()
    if now < room.locked_until:
        raise Refused("locked")
    # "auth" is a one-way value the browser computes from password + link secret.
    given = hashlib.sha256(str(body.get("auth", "")).encode()).digest()
    if not hmac.compare_digest(given, room.auth_hash):
        room.wrong += 1
        if room.wrong >= WRONG_PASSWORD_LIMIT:
            room.wrong, room.locked_until = 0, now + LOCK_SECONDS
        raise Refused("wrong_password")
    room.wrong = 0
    # Same browser coming back after a refresh keeps its seat.
    m = room.members.get(str(body.get("member", "")))
    # Same browser, but the tab was closed: give the seat back if it is not in use elsewhere.
    # The creator key works for the creator's own reserved seat in the same way.
    if m is None:
        m = room.members.get(str(body.get("mark", "")))
        if m is None and hmac.compare_digest(str(body.get("host_key", "")).encode(), room.host_key.encode()):
            m = next((x for x in room.members.values() if x.host), None)
        if m is not None and m.ws is not None:
            m = None
    if m is None:
        m = room.add_member()
    m.seen = now
    return {"id": m.id, "token": m.token, "host": m.host}


# ------------------------------------------------------------------ encrypted video
@app.post("/api/rooms/{rid}/video")
async def start_video(rid: str, request: Request):
    room = find_room(rid)
    member = find_member(room, request)
    if not member.host:
        raise HTTPException(403, "creator_only")
    body = await read_json(request)
    vid, size, meta = body.get("id"), body.get("size"), body.get("meta")
    if (not isinstance(vid, str) or not ID_RE.match(vid) or type(size) is not int
            or size < 1 or not isinstance(meta, str) or len(meta) > 8000):
        raise HTTPException(400, "bad_request")
    if size > MAX_VIDEO_MB * 1024 * 1024:
        raise Refused("too_big")
    others = sum(r.video.size for r in rooms.values() if r.video and r is not room)
    if others + size > MAX_TOTAL_MB * 1024 * 1024:
        raise Refused("server_full")
    if any(r.video and r.video.id == vid for r in rooms.values()):
        raise HTTPException(409, "exists")
    await drop_video(room, None)
    if rooms.get(rid) is not room or room.video:
        raise HTTPException(409, "try_again")
    room.video = Video(vid, member.id, size, meta)
    await room.broadcast({"type": "video", "video": room.video.public()})
    return {"ok": True}


def find_video(room: Room, vid: str, i: int) -> Video:
    v = room.video
    if v is None or v.id != vid or not 0 <= i < v.chunks:
        raise HTTPException(404, "no_video")
    return v


@app.put("/api/rooms/{rid}/video/{vid}/{i}")
async def put_chunk(rid: str, vid: str, i: int, request: Request):
    room = find_room(rid)
    member = find_member(room, request)
    v = find_video(room, vid, i)
    if v.uploader != member.id:
        raise HTTPException(403, "not_yours")
    expected = min(CHUNK, v.size - i * CHUNK) + TAG
    data = await read_limited(request, expected)
    if len(data) != expected:
        raise HTTPException(400, "wrong_size")
    try:
        await asyncio.to_thread(v.store.put, i, data)
    except KeyError:
        raise HTTPException(404, "no_video")
    was_complete = v.complete
    v.have.add(i)
    if not was_complete:
        v.touched = time.time()
        v.expires = v.touched + VIDEO_MINUTES * 60
        if v.complete:
            await room.broadcast({"type": "video_ready", "id": v.id,
                                  "expires": int(v.expires * 1000)})
    return {"ok": True}


@app.get("/api/rooms/{rid}/video/{vid}/{i}")
async def get_chunk(rid: str, vid: str, i: int, request: Request):
    room = find_room(rid)
    find_member(room, request)
    v = find_video(room, vid, i)
    if i not in v.have:
        return Response(status_code=202)  # still being uploaded, ask again
    try:
        data = await asyncio.to_thread(v.store.get, i)
    except KeyError:
        raise HTTPException(404, "no_video")
    return Response(data, media_type="application/octet-stream")


# ------------------------------------------------------------------ live connection
@app.websocket("/ws/{rid}")
async def live(ws: WebSocket, rid: str):
    if not same_origin(ws.headers):
        await ws.close(4403)
        return
    await ws.accept()
    room = rooms.get(rid)
    if room is None:
        await ws.close(4404)
        return
    try:
        first = json.loads(await asyncio.wait_for(ws.receive_text(), 10))
        me = room.members.get(str(first.get("token", "")))
    except Exception:
        me = None
    if me is None or rooms.get(rid) is not room:
        await ws.close(4401)
        return

    old, me.ws = me.ws, ws
    if old is not None:  # same person, newer tab: the old one is closed
        try:
            await old.close(4409)
        except Exception:
            pass
    room.last_active = time.time()
    if len(room.online()) > 1:
        room.had_guest = True
    if me.host:
        room.host_left = None
    await me.send({"type": "welcome", **room.host_info(), "id": me.id, "now": int(time.time() * 1000),
                   "members": [m.id for m in room.online() if m is not me],
                   "video": room.video.public() if room.video else None})
    await room.broadcast({"type": "join", "id": me.id, "host": me.host}, skip=me)

    try:
        while True:
            raw = await ws.receive_text()
            if len(raw) > 200_000 or not me.allowed():
                await ws.close(4429)
                break
            try:
                msg = json.loads(raw)
                kind = msg["type"]
            except Exception:
                continue
            if kind == "ping":
                await me.send({"type": "pong", "c": msg.get("c"), "now": int(time.time() * 1000)})
            elif kind == "relay":
                # "data" is encrypted. We only pass it on.
                out = {"type": "relay", "from": me.id, "data": str(msg.get("data", ""))}
                if msg.get("to"):
                    out["direct"] = True
                    for m in room.online():
                        if m.id == msg["to"]:
                            await m.send(out)
                else:
                    await room.broadcast(out, skip=me)
            elif kind == "extend" and me.host and room.video and room.video.complete:
                room.video.expires = time.time() + VIDEO_MINUTES * 60
                await room.broadcast({"type": "video_ready", "id": room.video.id,
                                      "expires": int(room.video.expires * 1000),
                                      "by": me.id})
            elif kind == "drop_video" and me.host:  # replaced by a link
                await drop_video(room, "replaced")
            elif kind == "end" and me.host:
                await destroy(room, "ended")
                return
    except (WebSocketDisconnect, RuntimeError):
        pass
    finally:
        if me.ws is ws:
            me.ws, me.seen = None, time.time()
            room.last_active = time.time()
            if rooms.get(rid) is room:
                if me.host:
                    room.host_left = time.time()
                await room.broadcast({"type": "leave", "id": me.id, **room.host_info()})


if __name__ == "__main__":
    import uvicorn
    port = int(os.getenv("PORT", "8000"))
    print(f"Two Seats is running: http://localhost:{port}")
    # Quiet log: room numbers and IP addresses are not written anywhere.
    uvicorn.run(app, host="0.0.0.0", port=port,
                access_log=False, log_level="warning", server_header=False, workers=1,
                ws_max_size=256 * 1024, ws_ping_interval=15, ws_ping_timeout=15)