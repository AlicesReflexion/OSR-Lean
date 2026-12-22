module

public import OSR.HeadSemantics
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
the function is defined only if the value of `p` is a natural number, at most `q`, and `p`, `q` and
the number of arguments agree.

It is defined for `p ≤ q`, where the series converges for every `z`, and for lower parameters that
are not `0, -1, -2, …`.  RUBI also uses `₃F₂`, which has a cut from `z = 1`; it has no meaning here.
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

/-- RUBI's `HypergeometricPFQ`, with the arguments `(p, a₁, …, a_p, b₁, …, b_q, z)`. -/
noncomputable def hypergeometricPFQ : HeadSem where
  sym := ⟨"rubi1", "HypergeometricPFQ"⟩
  real := some (.point (fun xs => match xs with
    | p :: xs => pfqApply realHypergeometricPFQ ⌊p⌋₊ xs | [] => 0) PFQDomain)
  complex := some (.point (fun xs => match xs with
    | p :: xs => pfqApply Toolkit.hypergeometricPFQ ⌊p.re⌋₊ xs | [] => 0) PFQDomain)

end OSR.Heads
