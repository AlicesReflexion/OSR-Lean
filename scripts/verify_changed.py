#!/usr/bin/env python3
"""Verify a change against a base revision, rechecking only what changed (`just verify-changed`).

    python3 scripts/verify_changed.py [BASE] [--out DIR] [--full-export] [--replay] [--replay-since REV]

BASE defaults to `sharom/main`; if that ref does not exist, the `main` branch of a remote that
points at Sharom-Labs/OSR-Lean is used.  The change is everything between the merge base of
BASE and HEAD and the working tree, untracked files included.  Steps, each of which must pass:

1. scan the added lines of changed Lean files for `sorry`, `admit`, `axiom`, `native_decide`,
   `implemented_by`, `extern` and `unsafe`;
2. write the generated module lists (`scripts/aggregate.py`) and build `OSR` and `OSRTest`
   (the tests run at elaboration); Lake rebuilds only modules whose inputs changed;
3. only with `--replay`: replay the changed OSR modules with `leanchecker`, `OSR_CHECK_JOBS` at
   a time (default 1; each replay needs about 3 GB), plus the generated catalogue when a
   catalogue changed (`--replay-since REV`, which implies `--replay`, replays only what changed
   since REV); the export (4) runs beside the replays.  Compiling a module already checks it in
   the kernel; the replay is a second, independent check;
4. export to DIR (default `generated`) with `scripts/export.py`, which audits the records of the
   catalogues; records sections unchanged since the last export come from its cache
   (`--full-export` audits everything);
5. validate the export against the interchange schema.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable)\s+)*axiom\b"
    r"|\bnative_decide\b|\bimplemented_by\b|\bextern\b|\bunsafe\b")
SCHEMA_FILES = ["trigonometry", "algebra", "logic", "calculus", "integration"]
# Changing one of these changes a generated catalogue.
CATALOGUE_INPUTS = re.compile(r"^OSR/(Records/.*|Integration|FractionalPower/Catalog)\.lean$")


def run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=ROOT, text=True, **kw)


def git(*args: str) -> str:
    return run(["git", *args], capture_output=True, check=True).stdout


def resolve_base(base: str, explicit: bool) -> str:
    if run(["git", "rev-parse", "--verify", "--quiet", base + "^{commit}"],
           capture_output=True).returncode == 0:
        return base
    if not explicit:
        for line in git("remote", "-v").splitlines():
            name, url = line.split()[:2]
            if re.search(r"Sharom-Labs/OSR-Lean(\.git)?$", url):
                return f"{name}/main"
    sys.exit(f"verify-changed: no revision {base}")


def changed_files(base: str) -> list[str]:
    merge_base = git("merge-base", base, "HEAD").strip()
    tracked = git("diff", "--name-only", "--diff-filter=d", merge_base).split()
    untracked = git("ls-files", "--others", "--exclude-standard").split()
    return sorted(set(tracked) | set(untracked))


def added_lines(base: str, path: str) -> list[tuple[int, str]]:
    """The lines of `path` that are new since the merge base (all lines of an untracked file)."""
    merge_base = git("merge-base", base, "HEAD").strip()
    if run(["git", "ls-files", "--error-unmatch", path], capture_output=True).returncode != 0:
        return list(enumerate((ROOT / path).read_text(encoding="utf-8").splitlines(), 1))
    out, n = [], 0
    for line in git("diff", "-U0", merge_base, "--", path).splitlines():
        if m := re.match(r"@@ -\S+ \+(\d+)", line):
            n = int(m.group(1))
        elif line.startswith("+") and not line.startswith("+++"):
            out.append((n, line[1:]))
            n += 1
    return out


def strip_comments(lines: list[tuple[int, str]]) -> list[tuple[int, str]]:
    """Drop line comments and block or doc comments (`/- … -/`) from added lines."""
    out, depth = [], 0
    for n, text in lines:
        kept, i = "", 0
        while i < len(text):
            if text.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif depth and text.startswith("-/", i):
                depth, i = depth - 1, i + 2
            elif not depth and text.startswith("--", i):
                break
            else:
                kept += "" if depth else text[i]
                i += 1
        out.append((n, kept))
    return out


START = time.monotonic()


def step(title: str) -> None:
    elapsed = int(time.monotonic() - START)
    print(f"== [{elapsed // 60}m{elapsed % 60:02d}s] {title}", flush=True)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("base", nargs="?")
    ap.add_argument("--out", default="generated")
    ap.add_argument("--full-export", action="store_true",
                    help="export everything anew instead of reusing unchanged sections")
    ap.add_argument("--replay", action="store_true",
                    help="also replay the changed modules with leanchecker")
    ap.add_argument("--replay-since", metavar="REV",
                    help="replay only modules changed since REV (default: BASE), e.g. a commit "
                         "whose modules were already replayed")
    a = ap.parse_args(argv)
    out = a.out
    base = resolve_base(a.base or "sharom/main", explicit=a.base is not None)
    files = changed_files(base)
    # Library and test sources; scripts/Export.lean is trusted maintainer code and uses `unsafe`.
    lean = [f for f in files if f.endswith(".lean") and f.startswith(("OSR", "OSRTest/"))
            and not f.startswith(("OSR/Generated/", "OSRTest/Generated/")) and (ROOT / f).exists()]
    print(f"verify-changed: {len(files)} files changed since {base} ({len(lean)} Lean files)")

    step("forbidden tokens in added lines")
    bad = [f"{f}:{n}: {t.strip()}" for f in lean
           for n, t in strip_comments(added_lines(base, f)) if FORBIDDEN.search(t)]
    if bad:
        print("\n".join(bad))
        print("FAILED: forbidden tokens")
        return 1

    step("generate and build OSR OSRTest")
    if run([sys.executable, "scripts/aggregate.py"]).returncode != 0:
        print("FAILED: scripts/aggregate.py")
        return 1
    if run(["lake", "build", "OSR", "OSRTest"]).returncode != 0:
        print("FAILED: build")
        return 1

    replay_files = changed_files(resolve_base(a.replay_since, True)) if a.replay_since else files
    replay = [f for f in replay_files if f in lean]
    mods = sorted({".".join(Path(f).with_suffix("").parts) for f in replay if f.startswith("OSR/")})
    if any(CATALOGUE_INPUTS.match(f) for f in replay) or "scripts/aggregate.py" in replay_files:
        mods.append("OSR.Generated.Catalogue")
    if not (a.replay or a.replay_since):
        mods = []
    jobs = max(1, int(os.environ.get("OSR_CHECK_JOBS", "1")))
    step(f"leanchecker on {len(mods)} changed modules ({jobs} at a time), export beside it"
         if mods else "export (no leanchecker replay; --replay adds it)")
    if Path(ROOT / out).exists():
        shutil.rmtree(ROOT / out)
    export = subprocess.Popen(
        [sys.executable, "scripts/export.py", out] + (["--full"] if a.full_export else []),
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def replay(m: str) -> tuple[str, int, str]:
        r = run(["lake", "env", "leanchecker", m], capture_output=True)
        return m, r.returncode, (r.stdout + r.stderr).strip()

    failed = []
    with ThreadPoolExecutor(jobs) as pool:
        for m, rc, log in pool.map(replay, mods):
            print(f"{'ok  ' if rc == 0 else 'FAIL'} {m}", flush=True)
            if rc != 0:
                failed.append(m)
                print(log[-2000:])
    export_log, _ = export.communicate()
    step("export")
    lines = export_log.strip().splitlines()
    print("\n".join(lines[-40:] if export.returncode else
                    [l for l in lines if l.startswith(("exported", "export:", "integration:",
                                                       "fractional powers:"))]))
    if failed:
        print(f"FAILED: leanchecker on {' '.join(failed)}")
        return 1
    if export.returncode != 0:
        print("FAILED: export")
        return 1

    step("validate")
    paths = [f"{out}/{name}.osr.json" for name in SCHEMA_FILES]
    if run(["uv", "run", "-q", "--script", "scripts/validate.py", "schemas/ruleset.schema.json",
            *paths]).returncode:
        print("FAILED: validate")
        return 1
    step("passed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
