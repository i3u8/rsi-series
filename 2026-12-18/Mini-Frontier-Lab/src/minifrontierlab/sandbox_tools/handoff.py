#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Hand a trial's declared artifacts from the agent's sandbox to a separate grader sandbox.

    handoff.py pack  --spec SPEC.json --out DIR       agent sandbox: tar the declared paths, each with its own excludes,
                                                      into DIR/artifacts.tar; write DIR/manifest.json (which paths
                                                      exist, the tar's size and sha256) and print it. If DIR's disk
                                                      lacks the room, DIR links to a folder in memory (room_for)
    handoff.py serve --dir DIR --port PORT            serve DIR's files over HTTP, with byte ranges
    handoff.py fetch --url-file F --size N --sha256 H download artifacts.tar in parallel byte ranges and check its size
                                                      and sha256; then unpack it at its absolute paths and make the
                                                      restored paths read-only (grader sandbox), or keep it to serve
                                                      again (--no-unpack); print a JSON summary. While it downloads it
                                                      prints a JSON progress line to stderr every minute. F holds the
                                                      URL, then any request headers, one "Name: value" per line (a
                                                      Modal connect token's Authorization)

The grader sees only what the agent delivered, so nothing on the grader's machine may be read through a link:
  - a link whose target lies inside the declared paths is kept as a link (it resolves to the delivered copy);
  - a link to a regular file outside them is delivered as a copy of that file (the agent's own file);
  - a link to a directory outside them, a dangling link and a special file (device, FIFO, socket) are left out;
  - a declared path that is itself a link arrives as a link to its target, and the target is delivered with it.
Each case is listed in the manifest's warnings.

Standard library only: it runs inside the task's own images. Paths in the archive are relative to /, so they unpack
where the agent left them.
"""
import argparse
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import threading
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

PART = 32 * 2**20
BLOCK = 4 * 2**20  # each part goes to disk in blocks, so 128 downloads hold about 512 MiB, not 128 whole parts
# Some GPU hosts send at about 200 KB/s per connection, so the rate grows with connections: on an "OpenStack Nova"
# host, 4, 32 and 96 connections gave 1.2, 7 and 16 MB/s. Elsewhere 32 already gave 330-630 MB/s.
WORKERS = 128
TRIES = 6
# fetch prints its progress this often; the runner reads the last line while it waits, so a slow transfer shows early.
PROGRESS_SEC = 60
MAX_LISTED = 50
# When the agent's disk can't hold the archive (a submission can be 150 GB, beside all that the agent left), it is packed
# in memory: in /dev/shm if that has room, else in a tmpfs mounted for it if the machine's free memory allows, with this
# to spare.
MEMORY_DIRS = ("/dev/shm",)
MEMORY_MOUNT = "/tmp/mfl_handoff_mem"
MEMORY_SPARE = 8 * 2**30


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(16 * 2**20), b""):
            h.update(block)
    return h.hexdigest()


def inside(path: str, bounds: list[str]) -> bool:
    return any(path == b or path.startswith(b.rstrip("/") + "/") for b in bounds)


def outside_links(roots: list[str], bounds: list[str]) -> tuple[list[str], list[str], list[str]]:
    """Walk the roots without following links. Returns (copy, leave_out, warnings): links to a regular file outside
    the bounds, which are delivered as a copy of it; links to anything else outside the bounds, dangling links and
    special files, which are left out."""
    copy, leave_out, warnings = [], [], []

    def check(p: str) -> None:
        mode = os.lstat(p).st_mode
        if stat.S_ISLNK(mode):
            target = os.path.realpath(p)
            hop = os.path.normpath(os.path.join(os.path.realpath(os.path.dirname(p)), os.readlink(p)))
            if os.path.exists(target) and inside(target, bounds) and inside(hop, bounds):
                return
            if os.path.isfile(target):
                copy.append(p)
                warnings.append(f"{p} links to {target}, outside the artifacts: delivered as a copy of that file")
            else:
                leave_out.append(p)
                what = "a directory" if os.path.isdir(target) else "a special file" if os.path.exists(target) else "nothing"
                warnings.append(f"{p} links to {target} ({what}) outside the artifacts: left out")
        elif not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
            leave_out.append(p)
            warnings.append(f"{p} is a special file: left out")

    for r in roots:
        check(r)
        if os.path.isdir(r) and not os.path.islink(r):
            for d, dirs, files in os.walk(r):
                for n in dirs + files:
                    check(os.path.join(d, n))
    return copy, leave_out, warnings


def tree_bytes(paths: list[str]) -> int:
    """The bytes of the regular files at and under the paths, links not followed: about what the archive holds."""
    total = 0
    for r in paths:
        if os.path.islink(r) or not os.path.exists(r):
            continue
        if os.path.isfile(r):
            total += os.lstat(r).st_size
            continue
        for d, _, files in os.walk(r):
            for n in files:
                try:
                    st = os.lstat(os.path.join(d, n))
                except OSError:
                    continue
                if stat.S_ISREG(st.st_mode):
                    total += st.st_size
    return total


def mem_available() -> int:
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    except OSError:
        pass
    return 0


def gb(n: int) -> str:
    return f"{n / 1e9:.1f} GB"


def room_for(out: Path, need: int) -> str | None:
    """Make sure an archive of about `need` bytes fits in `out` (an empty folder): if its disk lacks the room, `out`
    becomes a link to a folder in memory (see MEMORY_DIRS), so the file server and a re-grade find the archive at the
    same path. Returns a note for the manifest's warnings when the archive is not on the disk, or can't fit anywhere."""
    disk_free = shutil.disk_usage(out).free
    if disk_free >= need:
        return None
    place = None
    for base in MEMORY_DIRS:
        if os.path.isdir(base) and shutil.disk_usage(base).free >= need:
            place = Path(base) / "mfl_handoff"
            shutil.rmtree(place, ignore_errors=True)  # an earlier attempt's archive
            place.mkdir(parents=True)
            break
    if place is None:
        place = Path(MEMORY_MOUNT)
        if os.path.ismount(place):  # mounted by an earlier attempt: reuse it if it is big enough
            for child in place.iterdir():
                if child.is_dir() and not child.is_symlink():
                    shutil.rmtree(child, ignore_errors=True)
                else:
                    child.unlink()
            if shutil.disk_usage(place).free < need:
                return f"the disk has {gb(disk_free)} free for an archive of about {gb(need)}, and {place} is too small"
        else:
            if mem_available() < need + MEMORY_SPARE:
                return (f"the disk has {gb(disk_free)} free for an archive of about {gb(need)}, and the machine has "
                        f"{gb(mem_available())} of free memory: packing on the disk anyway")
            place.mkdir(parents=True, exist_ok=True)
            r = subprocess.run(["mount", "-t", "tmpfs", "-o", f"size={need + MEMORY_SPARE}", "tmpfs", str(place)],
                               capture_output=True, text=True)
            if r.returncode != 0:
                return (f"the disk has {gb(disk_free)} free for an archive of about {gb(need)}, and a tmpfs could not be "
                        f"mounted ({r.stderr.strip()[-200:]}): packing on the disk anyway")
    out.rmdir()
    os.symlink(place, out)
    return f"the disk had {gb(disk_free)} free for an archive of about {gb(need)}: packed in memory, in {place}"


def tar_append(tar: Path, args: list[str], warnings: list[str]) -> bool:
    r = subprocess.run(["tar", "-rf", str(tar)] + args, capture_output=True, text=True)
    if r.returncode == 1:  # some file changed or vanished while it was read
        warnings.append(r.stderr.strip()[-300:])
    elif r.returncode != 0:
        print(f"tar failed ({r.returncode}) for {args[-3:]}: {r.stderr[-2000:]}", file=sys.stderr)
        return False
    return True


def pack(a) -> int:
    spec = json.loads(Path(a.spec).read_text())
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    tar, staged = out / "artifacts.tar", out / "links"
    t0 = time.time()
    entries, missing, missing_required = [], [], []
    for s in spec:
        path = os.path.normpath(s["path"])
        if not os.path.lexists(path):
            missing.append(path)
            if s.get("required"):
                missing_required.append(path)
            continue
        roots = [os.path.realpath(path)] if os.path.islink(path) else [path]
        entries.append((path, roots, tuple(s.get("exclude") or [])))
    bounds = sorted({p for p, _, _ in entries} | {r for _, roots, _ in entries for r in roots})
    copy, leave_out, warnings = [], [], []
    for _, roots, _ in entries:
        c, lo, w = outside_links(roots, bounds)
        copy += [p for p in c if p not in copy]
        leave_out += [p for p in lo if p not in leave_out]
        warnings += [x for x in w if x not in warnings]
    need = tree_bytes([r for _, roots, _ in entries for r in roots] + copy)
    need += need // 100 + 64 * 2**20  # tar's headers and padding, generously
    note = room_for(out, need)
    if note:
        warnings.append(note)
    subprocess.run(["tar", "-cf", str(tar), "-T", "/dev/null"], check=True)
    listing = out / "left_out.txt"  # exact paths, matched literally and from the start of each member's name
    listing.write_text("".join(p.lstrip("/") + "\n" for p in copy + leave_out))
    groups: dict[tuple, list[str]] = {}
    for path, roots, excludes in entries:
        if os.path.islink(path):  # arrives as a link straight to its target, which is packed with it
            link = staged / path.lstrip("/")
            link.parent.mkdir(parents=True, exist_ok=True)
            if os.path.lexists(link):
                link.unlink()
            os.symlink(roots[0], link)
            if not tar_append(tar, ["-C", str(staged), path.lstrip("/")], warnings):
                return 1
        groups.setdefault(excludes, []).extend(r.lstrip("/") for r in roots)
    for excludes, paths in groups.items():
        user = [f"--exclude={x}" for x in excludes]
        if not tar_append(tar, ["-C", "/", "--ignore-failed-read"] + user
                          + ["--no-wildcards", "--anchored", f"--exclude-from={listing}"] + paths, warnings):
            return 1
        mine = [p.lstrip("/") for p in copy if inside(p, ["/" + x for x in paths])]
        if mine and not tar_append(tar, ["-C", "/", "--dereference", "--ignore-failed-read"] + user + mine, warnings):
            return 1
    restored = sorted({p for p, _, _ in entries} | {r for _, roots, _ in entries for r in roots})
    manifest = {"present": [p for p, _, _ in entries], "missing": missing, "missing_required": missing_required,
                "restored": restored, "copied_links": len(copy), "left_out": len(leave_out),
                "warnings": warnings[:MAX_LISTED] + ([f"... and {len(warnings) - MAX_LISTED} more"]
                                                     if len(warnings) > MAX_LISTED else []),
                "tar_bytes": tar.stat().st_size, "tar_sha256": sha256_file(tar), "pack_sec": round(time.time() - t0, 1)}
    (out / "manifest.json").write_text(json.dumps(manifest, indent=1))
    print(json.dumps(manifest))
    return 0


class Files(BaseHTTPRequestHandler):
    """GET and HEAD for the files directly inside the served folder, with a single byte range."""
    root = Path(".")

    def target(self):
        name = self.path.split("?", 1)[0].lstrip("/")
        p = self.root / name
        return p if name and "/" not in name and p.is_file() else None

    def do_HEAD(self):
        p = self.target()
        if p is None:
            return self.send_error(404)
        self.send_response(200)
        self.send_header("Content-Length", str(p.stat().st_size))
        self.send_header("Accept-Ranges", "bytes")
        self.end_headers()

    def do_GET(self):
        p = self.target()
        if p is None:
            return self.send_error(404)
        size = p.stat().st_size
        start, end = 0, size - 1
        rng = self.headers.get("Range", "")
        if rng.startswith("bytes="):
            a, _, b = rng[6:].partition("-")
            start = int(a) if a else max(0, size - int(b))
            end = min(int(b), size - 1) if a and b else end
            if start > end:
                self.send_response(416)
                self.send_header("Content-Range", f"bytes */{size}")
                return self.end_headers()
            self.send_response(206)
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        else:
            self.send_response(200)
        self.send_header("Content-Length", str(end - start + 1))
        self.send_header("Accept-Ranges", "bytes")
        self.end_headers()
        with open(p, "rb") as f:
            f.seek(start)
            left = end - start + 1
            while left > 0:
                block = f.read(min(left, 4 * 2**20))
                if not block:
                    break
                self.wfile.write(block)
                left -= len(block)

    def log_message(self, fmt, *args):  # keep the log small: one line per request is enough
        sys.stderr.write("%s %s\n" % (self.log_date_time_string(), fmt % args))


def serve(a) -> int:
    Files.root = Path(a.dir)
    ThreadingHTTPServer.daemon_threads = True
    ThreadingHTTPServer.request_queue_size = 4 * WORKERS  # the listen backlog; the default 5 is below WORKERS
    ThreadingHTTPServer(("0.0.0.0", a.port), Files).serve_forever()
    return 0


def url_and_headers(text: str) -> tuple[str, dict]:
    """The url file's first line, and the request headers on the lines after it."""
    lines = [line.strip() for line in text.strip().splitlines() if line.strip()]
    headers = dict(line.split(": ", 1) for line in lines[1:] if ": " in line)
    return lines[0].rstrip("/") + "/artifacts.tar", headers


def fetch(a) -> int:
    url, headers = url_and_headers(Path(a.url_file).read_text())
    dest = Path(a.work)
    dest.mkdir(parents=True, exist_ok=True)
    tar = dest / "artifacts.tar"
    t0 = time.time()
    with open(tar, "wb") as f:
        f.truncate(a.size)
    fd = os.open(tar, os.O_WRONLY)
    done, retries, lock, stop = [0], [0], threading.Lock(), threading.Event()

    def report() -> None:  # and once more when the download ends, so a reader doesn't take the checksum time for it
        last, t_last, ended = 0, t0, False
        while not ended:
            ended = stop.wait(PROGRESS_SEC)
            t, got = time.time(), done[0]
            print(json.dumps({"progress": True, "bytes_done": got, "bytes": a.size, "sec": round(t - t0, 1),
                              "MBps": round(got / 1e6 / max(t - t0, 0.1), 1),
                              "MBps_recent": round((got - last) / 1e6 / max(t - t_last, 0.1), 1),
                              "retries": retries[0]}), file=sys.stderr, flush=True)
            last, t_last = got, t

    def part(i: int) -> None:
        lo, hi = i * PART, min(a.size, (i + 1) * PART) - 1
        off = lo  # a retry asks for the rest of the part, from the first byte not yet written
        for attempt in range(1, TRIES + 1):
            if off > hi:
                return
            try:
                req = urllib.request.Request(url, headers={**headers, "Range": f"bytes={off}-{hi}"})
                with urllib.request.urlopen(req, timeout=300) as r:
                    if r.status != 206:
                        raise IOError(f"part {i}: the server answered {r.status} to a range request")
                    for block in iter(lambda: r.read(BLOCK), b""):
                        os.pwrite(fd, block, off)
                        off += len(block)
                        with lock:
                            done[0] += len(block)
                if off != hi + 1:
                    raise IOError(f"part {i}: got {off - lo} bytes, expected {hi - lo + 1}")
                return
            except Exception as e:  # noqa: BLE001
                if attempt == TRIES:
                    raise RuntimeError(f"part {i} failed after {TRIES} tries: {type(e).__name__}: {e}")
                with lock:
                    retries[0] += 1
                time.sleep(min(60, 5 * attempt))

    reporter = threading.Thread(target=report, daemon=True)
    reporter.start()
    try:
        if a.size:
            with ThreadPoolExecutor(WORKERS) as pool:
                list(pool.map(part, range((a.size + PART - 1) // PART)))
    finally:
        stop.set()
        reporter.join()
        os.close(fd)
    got = sha256_file(tar)
    summary = {"bytes": a.size, "download_sec": round(time.time() - t0, 1), "sha256_ok": got == a.sha256}
    summary["MBps"] = round(a.size / 1e6 / max(summary["download_sec"], 0.1), 1)
    if got != a.sha256:
        print(json.dumps(summary))
        print(f"sha256 mismatch: got {got}, expected {a.sha256}", file=sys.stderr)
        return 1
    if a.no_unpack:
        print(json.dumps(summary))
        return 0
    r = subprocess.run(["tar", "-xpf", str(tar), "-C", "/"], capture_output=True, text=True)
    if r.returncode != 0:
        print(f"unpacking failed ({r.returncode}): {r.stderr[-2000:]}", file=sys.stderr)
        return 1
    tar.unlink()
    for p in a.read_only or []:
        if os.path.lexists(p):
            subprocess.run(["chmod", "-R", "a-w", p], check=False)
    summary["restored"] = [p for p in a.read_only or [] if os.path.lexists(p)]
    summary["total_sec"] = round(time.time() - t0, 1)
    print(json.dumps(summary))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("pack")
    p.add_argument("--spec", required=True, help='JSON list of {"path", "exclude", "required"}')
    p.add_argument("--out", required=True)
    s = sub.add_parser("serve")
    s.add_argument("--dir", required=True)
    s.add_argument("--port", type=int, required=True)
    f = sub.add_parser("fetch")
    f.add_argument("--url-file", required=True)
    f.add_argument("--size", type=int, required=True)
    f.add_argument("--sha256", required=True)
    f.add_argument("--work", default="/tmp/mfl_handoff")
    f.add_argument("--no-unpack", action="store_true", help="keep the checked archive in --work (to serve it again)")
    f.add_argument("--read-only", nargs="*", help="restored paths to make read-only")
    a = ap.parse_args()
    return {"pack": pack, "serve": serve, "fetch": fetch}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
