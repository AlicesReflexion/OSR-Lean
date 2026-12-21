#!/usr/bin/env python3
"""Check one file through Angreal's resident checker (`just check-file FILE --resident`).

`check_file.py` calls this module; see CONTRIBUTING.md for setup.  A background server per
checkout keeps one `angreal-check` process, which imports a header's modules once and then
checks file after file against them.  The first check of a header pays the import (several
seconds); later ones pay only the file's own elaboration.  A different header, or a rebuilt
imported module, starts a fresh import.  The server stops after OSR_RESIDENT_IDLE seconds
without a request (default 7200, two hours), releasing its memory (about 3 GB), or on `--stop`.

A file passes only if Lean reports no error, the kernel accepts every declaration it adds
again, and none of them uses `sorry`, `native_decide` or a new axiom.  With `--lenient` the
exit status is `lean`'s instead (1 only for errors and kernel rejections), and the other
findings are warnings.

The checker is ANGREAL_CHECK, or `angreal-check` on PATH.  The server starts it through
OSR_LEAN_LAUNCHER (a command prefix, such as a wrapper that waits until the machine has memory
for another Lean process), or through `one-lean --admit-only` when `one-lean` is on PATH: that
waits for memory and an idle core once, then runs the checker without holding one of its build
slots, which an idle checker would otherwise keep for hours.
"""
from __future__ import annotations

import hashlib
import json
import os
import shlex
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

IDLE = float(os.environ.get("OSR_RESIDENT_IDLE", "7200"))
MISSING = """\
check-file: --resident needs Angreal's angreal-check, which was not found.
Build it from an Angreal checkout at the Lean version of this repository:

    git clone https://github.com/Sharom-Labs/Angreal.git
    cd Angreal && just build-checker     # or: lake -d checker build

then put Angreal's checker/.lake/build/bin on PATH, or set ANGREAL_CHECK to the executable.
It builds against Lean alone (no Mathlib).  Without --resident, check-file needs nothing more."""


def socket_path(root: Path) -> str:
    key = hashlib.sha256(str(root).encode()).hexdigest()[:16]
    return os.path.join(tempfile.gettempdir(), f"osr-resident-{key}.sock")


def checker_command() -> list[str] | None:
    checker = os.environ.get("ANGREAL_CHECK") or shutil.which("angreal-check")
    if not checker:
        return None
    launcher = os.environ.get("OSR_LEAN_LAUNCHER")
    prefix = shlex.split(launcher) if launcher is not None else \
        ([found, "--admit-only"] if (found := shutil.which("one-lean")) else [])
    return [*prefix, checker]


def ask(sock_path: str, message: dict) -> dict | None:
    """One exchange with the server; None if no server is listening."""
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        s.connect(sock_path)
    except OSError:
        s.close()
        return None
    with s, s.makefile("rw", encoding="utf-8") as stream:
        stream.write(json.dumps(message) + "\n")
        stream.flush()
        line = stream.readline()
    return json.loads(line) if line else {"failures": ["the resident server closed"]}


def serve(root: Path, setup: dict) -> None:
    """Hold one checker for `root` with `setup`; answer one request per connection."""
    sock_path = socket_path(root)
    if ask(sock_path, {"ping": True}) is not None:
        return  # another server already answers
    command = setup["command"] + setup["options"]
    env = {**os.environ, "LEAN_PATH": setup["lean_path"]}
    log = open(root / ".lake" / "resident-check.log", "a", encoding="utf-8")
    proc = None
    server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        os.unlink(sock_path)
    except FileNotFoundError:
        pass
    old_umask = os.umask(0o077)  # only this user may connect
    try:
        server.bind(sock_path)
    finally:
        os.umask(old_umask)
    server.listen()
    server.settimeout(IDLE)
    try:
        while True:
            try:
                conn, _ = server.accept()
            except TimeoutError:
                break
            with conn, conn.makefile("rw", encoding="utf-8") as stream:
                message = json.loads(stream.readline() or "{}")
                if message.get("ping"):
                    stream.write("{}\n")
                    continue
                if message.get("stop") or message.get("setup") != setup:
                    # A different LEAN_PATH, options or checker: the client starts a new server.
                    stream.write(json.dumps({"restart": True}) + "\n")
                    break
                if proc is None or proc.poll() is not None:
                    proc = subprocess.Popen(command, cwd=root, env=env, stdin=subprocess.PIPE,
                                            stdout=subprocess.PIPE, stderr=log, text=True,
                                            encoding="utf-8")
                proc.stdin.write(json.dumps(message["request"]) + "\n")
                proc.stdin.flush()
                reply = proc.stdout.readline()
                stream.write(reply or json.dumps(
                    {"ok": False, "failures": ["the resident checker exited"]}) + "\n")
    finally:
        server.close()
        try:
            os.unlink(sock_path)
        except FileNotFoundError:
            pass
        if proc is not None:
            proc.stdin.close()
            proc.wait()
        log.close()


def start_server(root: Path, setup: dict) -> None:
    subprocess.Popen([sys.executable, "-B", __file__, "--serve", str(root), json.dumps(setup)],
                     cwd=root, start_new_session=True, stdin=subprocess.DEVNULL,
                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def check(root: Path, file: Path, lean_path: str, options: list[str], lenient: bool) -> int:
    command = checker_command()
    if command is None:
        print(MISSING, file=sys.stderr)
        return 2
    opts = [x for o in options for x in ("-D", o.removeprefix("-D"))]
    setup = {"command": command, "options": opts, "lean_path": lean_path}
    message = {"setup": setup, "request": {"id": "check-file", "path": str(file)}}
    sock = socket_path(root)
    reply = ask(sock, message)
    if reply is not None and reply.get("restart"):
        reply = None
        time.sleep(0.2)  # let the old server release the socket
    if reply is None:
        start_server(root, setup)
        for _ in range(200):
            time.sleep(0.05)
            reply = ask(sock, message)
            if reply is not None and not reply.get("restart"):
                break
    if reply is None:
        print("check-file: the resident checker did not start; see .lake/resident-check.log",
              file=sys.stderr)
        return 1
    return report(file, reply, lenient)


def report(file: Path, r: dict, lenient: bool) -> int:
    shown = os.path.relpath(file)
    if shown.startswith(".."):
        shown = str(file)
    for m in r.get("messages", []):
        print(f"{shown}:{m['line']}:{m['column']}: {m['severity']}: {m['text']}")
    errors = any(m["severity"] == "error" for m in r.get("messages", []))
    rejected = False
    for f in r.get("failures", []):
        if f == "Lean reported errors":
            continue
        # Findings that `lean` itself would let pass: sorry, native_decide, new axioms.
        soft = " uses [" in f or f.startswith("declares the axiom")
        rejected |= not soft
        print(f"{shown}: {'warning' if soft and lenient else 'error'}: {f}")
    if lenient:
        return 1 if errors or rejected else 0
    return 0 if r.get("ok") else 1


def stop(root: Path) -> int:
    ask(socket_path(root), {"stop": True})
    return 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["--serve"]:
        serve(Path(sys.argv[2]), json.loads(sys.argv[3]))
