# Upgrade to Lean v4.36.0 and Mathlib `fc4f59e`

This branch (`lean-v4.36`) moves the OSR Lean library from Lean v4.35.0
and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` to Lean v4.36.0 and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Mathlib's `v4.36.0` tag).
It starts from upstream commit `807ac35`.

Rules followed by every patch:

- no statement is weakened, and no `sorry` or axiom is added;
- every proved, counterexample, unproved, and unsupported status stays the
  same, which the export audit checks (see "Verification" below);
- patches are local to the proof that broke, so each one can be reviewed and
  offered upstream on its own.

## Configuration

| File | Change | Why |
|---|---|---|
| `lean-toolchain` | `v4.35.0` to `v4.36.0` | target toolchain |
| `lakefile.toml` | Mathlib `rev` to `fc4f59e…` | target Mathlib (the `v4.36.0` tag) |
| `lake-manifest.json` | Mathlib and its dependencies at the revisions Mathlib `fc4f59e` pins | matches the target exactly, so an existing Mathlib build can be reused |

## Mathlib changes that broke proofs

### `Real.le` is no longer irreducible

Mathlib `56a0058` defined `≤` on `ℝ` with `private irreducible_def le`.
Mathlib `fc4f59e` uses a plain `private def le` (in
`Mathlib/Basic/Real/Basic.lean`), so `x ≤ y` on `ℝ` now unfolds to
`x < y ∨ x = y` at default transparency.  The `sampleDomain` tactic used in
the witness files runs `repeat' constructor`, which now splits a real `0 ≤ e`
goal into `Or.inl` and leaves the unprovable `0 < e` (for example `0 < z ^ 2`
for every `z`), where it used to stop and let `positivity` close `0 ≤ e`.

Fix: `attribute [local irreducible] Real.instLE` after the imports, which
restores the old opacity of real `≤` for that file only.  The proofs are
unchanged.

## Files changed

| File | Cause | Patch |
|---|---|---|
| `OSR/Handoff/Lp46AlgebraWitnesses.lean` | `Real.le` reducible | local `irreducible` on `Real.instLE` |
