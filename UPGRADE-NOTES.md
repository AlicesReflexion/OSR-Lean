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

### `irreducible_def` replaced by `@[no_expose] def`

Between `56a0058` and `fc4f59e` Mathlib replaced `irreducible_def` with
`@[no_expose] def` throughout (about a hundred definitions), relying on the
module system to keep the bodies opaque.  OSR's files are not `module`s, and
a non-module file sees the bodies of `@[no_expose]` definitions, so these
definitions became transparent to OSR's tactics.  Two kinds of failure
follow, both in proofs that are unchanged and were fine at `56a0058`:

- **Real `≤` and `<` unfold.**  `Real.le` and `Real.lt` used to be
  `private irreducible_def`.  Now `x ≤ y` on `ℝ` unfolds to `x < y ∨ x = y`,
  so `constructor` (in `repeat' constructor`, e.g. the `sampleDomain`
  macro) splits a goal `0 ≤ e` into `Or.inl` and leaves the false `0 < e`
  (e.g. `0 < z ^ 2` for every `z`), and `tauto` splits a hypothesis
  `0 ≤ e` into cases it cannot reassemble.
- **Real arithmetic and `Complex.exp` unfold.**  `Real.add`, `Real.mul`,
  `Real.neg`, `Real.inv'`, `Real.zero`, `Real.one`, `Real.sup`, `Real.inf`,
  and `Complex.exp` used to be irreducible.  Defeq checks and `whnf` (for
  example elaborating `zero ▸ Real.sinh_zero`, or `HasDerivAt.comp` on a
  real expression) now unfold real addition down to Cauchy sequences
  (`CauSeq.lim`, `Real.rec`) and run out of heartbeats.

Fix, per affected file: one line after the imports,

```lean
attribute [local irreducible] Real.instZero Real.instOne Real.instAdd Real.instNeg Real.instMul Real.instInv Real.instLT Real.instLE Real.instMax Real.instMin Complex.exp
```

The private definitions cannot be named from outside Mathlib, so the line
makes the public instances that wrap them irreducible instead.  The effect is
local to the file and restores the opacity those proofs were written
against.  No proof text changes.

A global alternative is to make every OSR file a `module` (then
`@[no_expose]` bodies are hidden again); that is a much larger change, left
for upstream to decide.

## Files changed

| File | Cause | Patch |
|---|---|---|
| `OSR/Handoff/Lp46AlgebraWitnesses.lean` | `Real.le` reducible | local `irreducible` on `Real.instLE` |
