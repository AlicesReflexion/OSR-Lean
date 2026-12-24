#!/usr/bin/env python3
"""Audit the proofs and export the interchange JSON (`just export`).

    python3 scripts/export.py [OUT] [--full] [--built]

OUT defaults to `generated`.  The Integration rules and the fractional-power records are not
listed anywhere: the exporter reads `data/layout-v2.tsv` (one row per rule, variants included)
and finds each rule's proofs by name in the row's proofs module (`OSRExport/Discovery.lean`).
`--full` exports everything from scratch (the nightly status refresh does).  Without it they are
exported section by section (the rows of one stated module, `OSR.Rubi.C<ch>.S<sec>.Stated`), and
a section whose stated module, proofs modules (`...Proofs<k>`, with everything they import) and
layout rows did not change since an earlier export is taken from the cache in
`.lake/export-cache/` instead of being audited again; the output is byte-identical to `--full`
(`just determinism` compares the two).  The cheap checks (which theorems exist, and where) run on
every rule every time, so a proof in the wrong module is refused even when no key changed.

The exporter's discovery code is the `OSRExport` library; this script builds it first, unless
`--built` says that the caller just did (starting Lake to find nothing to do takes 5 s).  What it does with
every node of the JSON is in `OSRText`, which imports core Lean only and is compiled to machine code; the
rest runs in Lean's interpreter, since compiling it would mean compiling Mathlib's C code.

This script hands the exporter the parts of the cache keys that need no Lean: a SHA-256 over
`scripts/Export.lean`, `OSRExport/Discovery.lean`, this script, the toolchain, the Lake manifest
and configuration, the digest's length, and the modules of the exporter's cached code (`ENGINE`
and what they import);
and for every OSR module, the SHA-256 of its compiled files (`.olean`, `.olean.private`,
`.olean.server`, `.ir`) and a key over its name, that hash and the keys of its imports.  The
exporter finds the modules each section depends on and builds its key from these (see the
section "Incremental export" of `scripts/Export.lean`).  File hashes are remembered by path,
size, modification and change time, and inode, so an unchanged file is not read again.
`OSR_SOURCE_DIGEST`, if set, replaces the digest of `scripts/source-digest.sh`.

While Lean starts, a few threads read the compiled files of every package into the file cache:
the exporter imports nearly all of them, and right after a build, with little free memory,
Lean's own page-by-page reads of them took twice as long.
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import aggregate  # noqa: E402

BUILD = ROOT / ".lake" / "build" / "lib" / "lean"
CACHE = ROOT / ".lake" / "export-cache"
ARTIFACTS = (".olean", ".olean.private", ".olean.server", ".ir")
FORMAT = "osr-export-cache 2"
KEEP = ("hashes.json", "request.json")

# The modules whose code the cached part of the exporter runs (with everything they import).
# The exporter fails, naming the module, if its cached code uses an OSR module outside them.
ENGINE = ["OSR.Export", "OSR.Calculus", "OSR.Registry", "OSR.FractionalPower.Entry",
          "OSR.FractionalPower.Semantics", "OSR.HeadSemantics"]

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


def is_osr(m: str) -> bool:
    return m == "OSR" or m.startswith("OSR.")


def closure(graph: dict[str, list[str]], roots: list[str]) -> set[str]:
    seen, stack = set(), list(roots)
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack += graph.get(m, [])
    return seen


class Hasher:
    """SHA-256 of files, remembered by path, size, mtime, ctime and inode."""

    def __init__(self, path: Path):
        self.path = path
        try:
            self.memo = json.loads(path.read_text())
        except (OSError, ValueError):
            self.memo = {}
        self.used: dict[str, list] = {}

    def file(self, p: Path) -> str:
        st = p.stat()
        stamp = [st.st_size, st.st_mtime_ns, st.st_ctime_ns, st.st_ino]
        old = self.memo.get(str(p))
        if old and old[:4] == stamp:
            digest = old[4]
        else:
            h = hashlib.sha256()
            with open(p, "rb") as f:
                while chunk := f.read(1 << 22):
                    h.update(chunk)
            digest = h.hexdigest()
        self.used[str(p)] = stamp + [digest]
        return digest

    def module(self, m: str) -> str | None:
        """The hash of a module's compiled files, or None if it is not built."""
        base = BUILD / Path(*m.split("."))
        files = [base.with_name(base.name + ext) for ext in ARTIFACTS]
        found = [f for f in files if f.exists()]
        if not found:
            return None
        return hashlib.sha256("".join(f"{f.name} {self.file(f)}\n" for f in found).encode()).hexdigest()

    def save(self) -> None:
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.used))
        tmp.replace(self.path)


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


def request(digest: str) -> dict:
    """The cache request for the exporter: the common part of every key, and the hashes and
    import-closure keys of every OSR module (the exporter picks the modules of each section)."""
    sources = source_modules()
    graph = {m: sorted({i for i in imports_of(p) if is_osr(i)}) for m, p in sources.items()}
    hasher = Hasher(CACHE / "hashes.json")
    # Read and hash with a few threads (hashlib releases the interpreter lock).
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        own = dict(zip(sources, pool.map(hasher.module, sources)))
    keys: dict[str, str] = {}

    def key(m: str) -> str:
        # Iteratively, imports first: the graph is deep.
        stack = [m]
        while stack:
            x = stack[-1]
            if x in keys:
                stack.pop()
                continue
            todo = [i for i in graph.get(x, []) if i not in keys]
            if todo:
                stack += todo
                continue
            h = hashlib.sha256(f"{x} {own.get(x) or ''}\n".encode())
            for i in graph.get(x, []):
                h.update(f"{i} {keys[i]}\n".encode())
            keys[x] = h.hexdigest()
            stack.pop()
        return keys[m]

    common = hashlib.sha256()
    common.update(f"{FORMAT}\ndigest length {len(digest)}\n".encode())
    for f in ("scripts/Export.lean", "OSRExport/Discovery.lean", "OSRExport/SettledHeads.lean",
              "OSRExport/RuleIndex.lean", "OSRExport/StandardForm.lean",
              "OSRText/Json.lean", "OSRText/StandardForm.lean", "OSRText/Table.lean",              "scripts/export.py",
              "lean-toolchain", "lake-manifest.json", "lakefile.toml"):
        common.update(f"{f} {hasher.file(ROOT / f)}\n".encode())
    for m in ENGINE:
        common.update(f"engine {m} {key(m)}\n".encode())
    hasher.save()
    return {"dir": str(CACHE), "common": common.hexdigest(),
            "engine": sorted(closure(graph, ENGINE)),
            "modules": [{"module": m, "own": own[m] or "", "key": key(m), "imports": graph[m]}
                        for m in sorted(sources)]}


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
    full = "--full" in argv
    built = "--built" in argv
    rest = [a for a in argv if a not in ("--full", "--built")]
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
    if not built and subprocess.run(["lake", "build", "OSRExport"], cwd=ROOT,
                                    env={**os.environ, "LAKE_RESTORE_ARTIFACTS": "true"}).returncode != 0:
        print("could not build the OSRExport library", file=sys.stderr)
        return 1
    if not restore():
        print("could not build the OSR library", file=sys.stderr)
        return 1
    env = {**os.environ, "OSR_OUT_DIR": out, "OSR_SOURCE_DIGEST": digest}
    env.pop("OSR_EXPORT_CACHE", None)
    command = ["lake", "env", "lean", *text_library(), "scripts/Export.lean"]
    if not full:
        start = time.monotonic()
        CACHE.mkdir(parents=True, exist_ok=True)
        req = request(digest)
        (CACHE / "request.json").write_text(json.dumps(req))
        env["OSR_EXPORT_CACHE"] = str(CACHE / "request.json")
        print(f"export: cache keys in {time.monotonic() - start:.1f} s", flush=True)
        if path := lean_path():
            env["LEAN_PATH"] = path
            command = ["lean", *text_library(), "scripts/Export.lean"]
    threading.Thread(target=prefetch, args=([d for d in package_dirs() if d.is_dir()],),
                     daemon=True).start()
    rc = subprocess.run(command, cwd=ROOT, env=env).returncode
    if rc == 0 and not full:
        # The exporter removes the section files it did not use; remove anything else.
        for p in CACHE.iterdir():
            if not (p.name in KEEP or p.name.startswith("sec-")):
                p.unlink()
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
