# Entry points for the Lean-native OSR core.

export PATH := env_var('HOME') + "/.elan/bin:" + env_var('PATH')

# Fetch pinned dependencies and the prebuilt Mathlib cache.
setup:
	lake exe cache get

# Write the generated module lists (OSR/Generated/, OSRTest/Generated/; not
# committed) from the files on disk: every recipe that builds runs it first.
gen:
	python3 scripts/aggregate.py

# Compile the registry, the rules and their proofs (kernel-checked).
build: gen
	lake build

# Run the test library (#guard checks and examples).
test: gen
	lake build OSRTest

# Build the documentation and LLM text exports under docs/build/.
doc:
	julia --project=docs -e 'using Pkg; Pkg.instantiate(); include("docs/make.jl")'

# Replay every compiled OSR module in the kernel with leanchecker.  Each replay
# loads Mathlib (about 3 GB of memory), so replays run one at a time unless
# OSR_CHECK_JOBS asks for more in parallel; any failure fails the recipe.
check: gen
	python3 scripts/aggregate.py modules | xargs -P "${OSR_CHECK_JOBS:-1}" -I{} sh -c 'lake env leanchecker {} || exit 255'

# Elaborate one file with lean directly, without Lake's replay of every trace
# (about 15 s): `just check-file OSR/Rubi/C2/S2_1/Proofs.lean`.  Builds the file's
# imports with Lake first if one of them is older than its source.  --resident
# keeps the imports loaded between runs and also rejects sorry, native_decide and
# new axioms (--lenient: exit like lean); `just check-file --stop` frees it.  It
# needs Angreal's angreal-check (CONTRIBUTING.md, "Checking one file").
check-file file *options: gen
	python3 scripts/check_file.py {{file}} {{options}}

# Write a one-theorem scratch file for a rule, with its unit's imports, under
# .scratch/ (ignored): `just scratch integration.rubi_1_1_1_2_r5 [real|complex]
# [v1|fractional|v2|v2fractional]`.  Check it with `just check-file .scratch/<file> --resident`.
scratch rule *args:
	python3 scripts/work/scratch.py {{rule}} {{args}}

# Write the work lists (index, one page per unit, good first proofs, work.json)
# under generated/work from site/data.json, data/layout-v2.tsv and data/claims.tsv.
work out="generated/work":
	python3 scripts/work/work_lists.py --out {{out}}

# Check that a change touches only units its author has claimed:
# `just scope HANDLE [BASE]` on the branch to check.
scope handle base="sharom/main":
	git diff --name-status {{base}}...HEAD | python3 scripts/work/claims.py scope {{handle}} - --base {{base}}

# Check your change while you work and before you hand it in: builds only the modules that you
# added or edited, and stops if the change would make many old proofs be checked again.
# `just check-mine --plan` only counts them (scripts/check_mine.py).  It also stops at a new
# import of another section's rules.
[positional-arguments]
check-mine *options:
	python3 scripts/check_mine.py "$@"
# `just check-mine --plan` only counts them (scripts/check_mine.py).
check-mine *options:
	python3 scripts/check_mine.py {{options}}

# Verify a change against `base` when it is merged: build and test (only what changed is
# rebuilt), export, and validate.  Options after the base: --out DIR, --replay
# (leanchecker replay of the modules changed since `base`, OSR_CHECK_JOBS in
# parallel), --replay-since REV (see the script).
verify-changed base="sharom/main" *options:
	python3 scripts/verify_changed.py {{base}} {{options}}

# Audit proofs and export the interchange JSON: `just export [OUT] [--full]`, OUT
# defaulting to `generated`.  Sections unchanged since the last export come from
# the cache in .lake/export-cache; `--full` audits and exports everything anew.
export *args:
	python3 scripts/export.py {{args}}

# Export in full and incrementally, and require byte-identical output.
determinism:
	rm -rf /tmp/osr-a /tmp/osr-b
	just export /tmp/osr-a --full
	just export /tmp/osr-b
	diff -r /tmp/osr-a /tmp/osr-b

# Validate the generated JSON against the interchange schema (jsonschema-rs,
# through uv: scripts/validate.py declares its dependency inline).
validate out="generated":
	uv run -q --script scripts/validate.py schemas/ruleset.schema.json {{out}}/trigonometry.osr.json {{out}}/algebra.osr.json {{out}}/logic.osr.json {{out}}/calculus.osr.json {{out}}/integration.osr.json

# Write docs/shared-lemmas.md, the list of shared lemma files, from the comments at their tops.
lemma-index *options:
	python3 scripts/lemma_index.py {{options}}

# Regenerate STATUS.md and site/data.json from an export directory written by
# `just export` (scripts/status_inventory.py; `--issues DIR` adds the chapter
# tracking-issue bodies).
status export="generated" commit=`git rev-parse --short HEAD`:
	python3 scripts/status_inventory.py {{export}} --commit {{commit}}
	python3 scripts/lemma_index.py

# Everything CI runs.
ci: build test check export determinism validate
