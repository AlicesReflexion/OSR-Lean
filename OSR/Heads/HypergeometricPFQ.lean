module

public import OSR.HeadSemantics
public import OSR.Toolkit.Hypergeometric3F2
public import OSR.Toolkit.HypergeometricPFQ

@[expose] public section

/-!
# `HypergeometricPFQ[{a₁, …, a_p}, {b₁, …, b_q}, z]`

The generalized hypergeometric function `Σ (a₁)ₙ … (a_p)ₙ / ((b₁)ₙ … (b_q)ₙ n!) zⁿ` (DLMF 16.2.1).

A head takes a flat list of arguments, so RUBI's two lists are written one after the other, with the
number of upper parameters in front:

`(p, a₁, …, a_p, b₁, …, b_q, z)`.

`p` is a literal: the generator writes the length of the first list, and `scripts/validate.py`
refuses an exported rule with any other expression there, or with a `p` that is out of range.  Here
the function is defined only if the value of `p` is a natural number and `p`, `q` and the number of
arguments agree.

It is defined for `p ≤ q`, where the series converges for every `z`, and for lower parameters that
are not `0, -1, -2, …`.  RUBI also uses `₃F₂`, which has a branch cut along `[1, ∞)`.  It is defined
here only in RUBI's form `₃F₂(1, s, s; s + 1/2, s + 1; z)`, for `z` off the cut and for `s` with neither
`s` nor `s - 1/2` among `0, -1, -2, …` (OSR/Toolkit/Hypergeometric3F2.lean, with the proof that this is
the sum of the series for `|z| < 1`).
`hypergeometricPFQ_ofReal` says that the complex function extends the real one.

Convention: Mathematica's `HypergeometricPFQ`
(reference.wolfram.com/language/ref/HypergeometricPFQ.html).
Checked numerically with Wolfram Engine 15.0: `HypergeometricPFQ` minus 121 terms of the series is below
`1e-26` for `(a; b; z)` = `(1/2, 1/2; 3/2, 3/2; -2.3)`, `(1, 1; 3/2, 2; 1.4-2i)`,
`(1/2, 1; 3/2, 3/2; 3.3)`, `(1, 1, 1; 2, 2, 2; -4.1)`, `(1, 1, 1; 2, 2, 2; 2.5+3i)`,
`(0.7, 0.7; 1.7, 1.7; -1.2)`, `(s, s; s+1, s+1; 2-i)` with `s = -1.3+0.5i`, and
`(0.85; 1.85, 0.7; -2.25)`.
-/

namespace OSR.Heads

open OSR.Toolkit

/-- The value for the arguments `xs = (a₁, …, a_p, b₁, …, b_q, z)`. -/
def pfqApply {𝕜 : Type} [Zero 𝕜] (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) (p : ℕ) (xs : List 𝕜) : 𝕜 :=
  F (xs.take p) (xs.drop p).dropLast (xs.getLastD 0)

/-- Where `pFq` is defined, for the arguments `(p, a₁, …, a_p, b₁, …, b_q, z)`. -/
def PFQDomain {𝕜 : Type} [Field 𝕜] : List 𝕜 → Prop
  | [] => False
  | p :: xs => ∃ k : ℕ, p = k ∧ 2 * k + 1 ≤ xs.length ∧
      ∀ b ∈ (xs.drop k).dropLast, ∀ m : ℕ, b ≠ -m

/-- Where `₃F₂` is defined, for the arguments `(3, 1, s, s, s + 1/2, s + 1, z)`; `Off z` says that `z` is
not on the cut. -/
def ThreeF2Domain {𝕜 : Type} [Field 𝕜] (Off : 𝕜 → Prop) (p a s s' c d z : 𝕜) : Prop :=
  p = 3 ∧ a = 1 ∧ s' = s ∧ c = s + 1 / 2 ∧ d = s + 1 ∧ ¬NonposInt s ∧ ¬NonposInt (s - 1 / 2) ∧ Off z

/-- Where `HypergeometricPFQ` is defined: `p ≤ q`, or `₃F₂` in RUBI's form. -/
def PFQCutDomain {𝕜 : Type} [Field 𝕜] (Off : 𝕜 → Prop) : List 𝕜 → Prop
  | [p, a, s, s', c, d, z] => PFQDomain [p, a, s, s', c, d, z] ∨ ThreeF2Domain Off p a s s' c d z
  | xs => PFQDomain xs

/-- The value: `T s z` for `(3, a, s, s', c, d, z)`, and otherwise that of `F` for `p` upper
parameters. -/
noncomputable def pfqCutApply {𝕜 : Type} [Field 𝕜] (T : 𝕜 → 𝕜 → 𝕜) (nat : 𝕜 → ℕ)
    (F : Multiset 𝕜 → Multiset 𝕜 → 𝕜 → 𝕜) : List 𝕜 → 𝕜
  | [p, a, s, s', c, d, z] =>
    open Classical in if p = 3 then T s z else pfqApply F (nat p) [a, s, s', c, d, z]
  | p :: xs => pfqApply F (nat p) xs
  | [] => 0

/-- RUBI's `HypergeometricPFQ`, with the arguments `(p, a₁, …, a_p, b₁, …, b_q, z)`. -/
noncomputable def hypergeometricPFQ : HeadSem where
  sym := ⟨"rubi1", "HypergeometricPFQ"⟩
  real := some (.point (pfqCutApply realHypergeometric3F2 (⌊·⌋₊) realHypergeometricPFQ)
    (PFQCutDomain (· < 1)))
  complex := some (.point (pfqCutApply hypergeometric3F2 (⌊·.re⌋₊) Toolkit.hypergeometricPFQ)
    (PFQCutDomain fun z => 1 - z ∈ Complex.slitPlane))

end OSR.Heads
