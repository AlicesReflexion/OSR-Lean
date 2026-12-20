module

/-!
# OSR

The library has no hand-written list of its modules, so that adding a module touches only new
files.  `lake build` builds every module under `OSR/` (`globs` in `lakefile.toml`).  To import
every module, import `OSR.Generated.All`, which `scripts/aggregate.py` writes from the files on
disk (`just gen`; every `just` recipe that builds runs it first).
-/
