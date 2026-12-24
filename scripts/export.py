#!/usr/bin/env python3
"""Audit the proofs and export the interchange JSON (`just export`).

    python3 scripts/export.py [OUT] [--built] [--interpreted]

OUT defaults to `generated`.  The Integration rules and the fractional-power records are not
listed anywhere: the exporter reads `data/layout-v2.tsv` (one row per rule, variants included)
and finds each rule's proofs by name in the row's proofs module (`OSRExport/Discovery.lean`).
Every export audits every rule and writes every file.

The exporter's discovery code is the `OSRExport` library; this script builds it first, unless
`--built` says that the caller just did (starting Lake to find nothing to do takes 5 s).  What it does with
every node of the JSON is in `OSRText`, which imports core Lean only and is compiled to machine code; the
rest runs in Lean's interpreter, since compiling it would mean compiling Mathlib's C code.
`--interpreted` interprets `OSRText` too: slower, with the same result (`just determinism` compares the two).
`OSR_SOURCE_DIGEST`, if set, replaces the digest of `scripts/source-digest.sh`.

While Lean starts, a few threads read the compiled files of every package into the file cache:
the exporter imports nearly all of them, and right after a build, with little free memory,
Lean's own page-by-page reads of them took twice as long.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import threading
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import aggregate  # noqa: E402

BUILD = ROOT / ".lake" / "build" / "lib" / "lean"

IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")


def source_modules() -> dict[str, Path]:
    mods = {"OSR": ROOT / "OSR.lean"}
    for p in (ROOT / "OSR").rglob("*.lean"):
        mods[aggregate.module_name(p)] = p
    return mods


def imports_of(path: Path) -> list[str]:
    """The modules a source file imports (its header: everything before the first command)."""
    out, comment = [], 0
    for line in path.read_text(encoding="utf-8").splitlines():
        s = line.strip()
        if comment:
            comment += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            comment = s.count("/-") - s.count("-/")
            continue
        if not s or s.startswith("--") or s in ("module", "prelude"):
            continue
        m = IMPORT.match(s)
        if not m:
            break
        out += m.group(1).split()
    return out


def prefetch(dirs: list[Path]) -> None:
    """Read the compiled files under `dirs` once, so that Lean finds them in the file cache
    (daemon threads: an export that ends first does not wait for them)."""
    files = iter([p for d in dirs for p in d.rglob("*") if p.suffix in (".olean", ".private", ".ir")])
    lock = threading.Lock()

    def reader() -> None:
        while True:
            with lock:
                p = next(files, None)
            if p is None:
                return
            try:
                with open(p, "rb", buffering=0) as f:
                    while f.read(1 << 23):
                        pass
            except OSError:
                pass

    for _ in range(4):
        threading.Thread(target=reader, daemon=True).start()


def package_dirs() -> list[Path]:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    return [ROOT / ".lake" / "packages" / p["name"] / ".lake" / "build" / "lib" / "lean"
            for p in manifest["packages"]] + [BUILD]


def lean_path() -> str | None:
    """LEAN_PATH as `lake env` sets it (calling lean directly saves Lake's startup, about 4 s),
    or None if OSR or Mathlib is not built.  A package with no compiled modules (`Cli`, which
    only Mathlib's executables use) is left out: nothing the library imports is in it."""
    dirs = package_dirs()
    mathlib = ROOT / ".lake" / "packages" / "mathlib" / ".lake" / "build" / "lib" / "lean"
    if not (BUILD.is_dir() and mathlib.is_dir()):
        return None
    return os.pathsep.join(str(d) for d in dirs if d.is_dir())


def text_library() -> list[str]:
    """The option that loads the machine code of `OSRText`, which Lake builds with `OSRExport`.
    Without it Lean interprets those modules: slower, with the same result."""
    found = [p for p in (ROOT / ".lake" / "build" / "lib").glob("libOSR_OSRText.*")
             if p.suffix in (".dylib", ".so", ".dll")]
    if not found:
        print("export: OSRText is not compiled; Lean interprets it", flush=True)
    return [f"--load-dynlib={p}" for p in found[:1]]


def restore() -> bool:
    """Put the compiled files the exporter reads under `.lake/build`.  With a Lake artifact cache
    (`LAKE_ARTIFACT_CACHE`), a module taken from the cache has no files there: Lake copies them
    when asked to.  Without the cache, this builds the modules that are missing."""
    library = [m for m in source_modules() if m.startswith("OSR.")]
    library += [f"OSRExport.{f.stem}" for f in sorted((ROOT / "OSRExport").glob("*.lean"))]
    missing = [m for m in library if not (BUILD / Path(*m.split("."))).with_suffix(".olean").exists()]
    if not missing:
        return True
    print(f"export: {len(missing)} modules have no compiled files in .lake/build "
          f"({missing[0]}, ...): restoring or building them", flush=True)
    return subprocess.run(["lake", "-q", "build", "OSR", "OSRExport"], cwd=ROOT,
                          env={**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}).returncode == 0


def main(argv: list[str]) -> int:
    options = ("--built", "--interpreted")
    rest = [a for a in argv if a not in options]
    if len(rest) > 1 or any(a.startswith("-") for a in rest):
        print(__doc__, file=sys.stderr)
        return 2
    out = rest[0] if rest else "generated"
    if aggregate.main(["--check"]):
        print("generated module lists are out of date: run just build", file=sys.stderr)
        return 1
    digest = os.environ.get("OSR_SOURCE_DIGEST") or subprocess.run(
        ["bash", str(ROOT / "scripts" / "source-digest.sh")], check=True, capture_output=True,
        text=True).stdout.strip()
    if "--built" not in argv and subprocess.run(["lake", "build", "OSRExport"], cwd=ROOT,
                                    env={**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}).returncode != 0:
        print("could not build the OSRExport library", file=sys.stderr)
        return 1
    if not restore():
        print("could not build the OSR library", file=sys.stderr)
        return 1
    env = {**os.environ, "OSR_OUT_DIR": out, "OSR_SOURCE_DIGEST": digest}
    native = [] if "--interpreted" in argv else text_library()
    command = ["lake", "env", "lean", *native, "scripts/Export.lean"]
    if path := lean_path():
        env["LEAN_PATH"] = path
        command = command[2:]
    threading.Thread(target=prefetch, args=([d for d in package_dirs() if d.is_dir()],),
                     daemon=True).start()
    return subprocess.run(command, cwd=ROOT, env=env).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
