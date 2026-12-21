#!/usr/bin/env python3
"""Elaborate one Lean file directly, as Lake would (`just check-file FILE`).

    python3 scripts/check_file.py FILE [--resident [--lenient]]
    python3 scripts/check_file.py --stop

Before it builds anything, Lake replays the traces of every job the target depends on, about
15 s for any OSR module even when nothing changed.  This script runs `lean FILE` directly, with
the LEAN_PATH and the options (`leanOptions` of `lakefile.toml`) that Lake would use, so the
time is Lean's alone.

The file's OSR imports must be compiled.  The script checks that every OSR or OSRTest module
the file imports, directly or not, has a compiled file no older than its source, or a source
that Lake found up to date when this script last asked it (Lake compares contents, so after a
branch switch a source can be newer than its unchanged compiled file; `.lake/check-file.json`
remembers the size and modification time of such sources).  If one has neither, it builds the
file's imports with Lake first.  It does not check what Lake checks beyond that, such as an
import compiled against an older version of its own imports.  The file itself is only
elaborated: nothing is written.

`--resident` checks the file through Angreal's resident checker instead (`resident_check.py`):
the imports stay loaded between runs, and the file must also be free of `sorry`,
`native_decide` and new axioms.  `--stop` stops the resident checker.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import aggregate  # noqa: E402
from export import BUILD, imports_of, lean_path  # noqa: E402

LIBRARIES = ("OSR", "OSRTest")
STAMPS = ROOT / ".lake" / "check-file.json"


def sources() -> dict[str, Path]:
    mods = {}
    for lib in LIBRARIES:
        if (ROOT / f"{lib}.lean").exists():
            mods[lib] = ROOT / f"{lib}.lean"
        for p in (ROOT / lib).rglob("*.lean"):
            mods[aggregate.module_name(p)] = p
    return mods


def stamp(p: Path) -> list[int]:
    st = p.stat()
    return [st.st_size, st.st_mtime_ns]


def closure(file: Path, mods: dict[str, Path]) -> list[str]:
    """The OSR and OSRTest modules the file imports, directly or not."""
    seen, stack = set(), [i for i in imports_of(file) if i in mods]
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack += [i for i in imports_of(mods[m]) if i in mods]
    return sorted(seen)


def stale(deps: list[str], mods: dict[str, Path], known: dict[str, list[int]]) -> list[str]:
    """The modules of `deps` with no compiled file, or with one older than their source that
    Lake did not find up to date at the source's current size and modification time."""
    out = []
    for m in deps:
        olean = BUILD / Path(*m.split(".")).with_suffix(".olean")
        if not olean.exists():
            out.append(m)
        elif olean.stat().st_mtime_ns < mods[m].stat().st_mtime_ns and \
                known.get(str(mods[m])) != stamp(mods[m]):
            out.append(m)
    return out


def flat_options(table: dict, prefix: str = "") -> list[tuple[str, object]]:
    """A TOML table as dotted option names: TOML reads `pp.unicode.fun = true` as nested tables."""
    out = []
    for k, v in table.items():
        if isinstance(v, dict):
            out += flat_options(v, f"{prefix}{k}.")
        else:
            out.append((prefix + k, v))
    return out


def options() -> list[str]:
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    return [f"-Dweak.{k}={str(v).lower() if isinstance(v, bool) else v}"
            for k, v in flat_options(config.get("leanOptions", {}))]


def prepare(file: Path) -> tuple[int, str | None]:
    """Build the file's imports if they are stale; the exit code and the LEAN_PATH."""
    mods = sources()
    deps = closure(file, mods)
    try:
        known = json.loads(STAMPS.read_text())
    except (OSError, ValueError):
        known = {}
    old = stale(deps, mods, known)
    path = lean_path()
    if old or path is None:
        why = f"{len(old)} imported modules are not compiled or older than their sources" if old \
            else "the dependencies are not built"
        print(f"check-file: {why}; building the file's imports with Lake", flush=True)
        rc = subprocess.run(["lake", "build", *[i for i in imports_of(file) if i in mods]],
                            cwd=ROOT).returncode
        if rc != 0:
            return rc, None
        known.update({str(mods[m]): stamp(mods[m]) for m in deps})
        STAMPS.write_text(json.dumps(known))
        path = lean_path()
    return 0, path


def main(argv: list[str]) -> int:
    flags = {a for a in argv if a.startswith("-")}
    files = [a for a in argv if not a.startswith("-")]
    if flags == {"--stop"} and not files:
        import resident_check  # noqa: PLC0415
        return resident_check.stop(ROOT)
    if len(files) != 1 or not flags <= {"--resident", "--lenient"} or \
            ("--lenient" in flags and "--resident" not in flags):
        print(__doc__, file=sys.stderr)
        return 2
    file = Path(files[0]).resolve()
    if not file.is_file():
        print(f"check-file: no such file: {files[0]}", file=sys.stderr)
        return 2
    rc, path = prepare(file)
    if rc != 0:
        return rc
    if "--resident" in flags:
        import resident_check  # noqa: PLC0415
        return resident_check.check(ROOT, file, path or "", options(),
                                    lenient="--lenient" in flags)
    env = {**os.environ, "LEAN_PATH": path or ""}
    return subprocess.run(["lean", *options(), str(file)], cwd=ROOT, env=env).returncode


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
