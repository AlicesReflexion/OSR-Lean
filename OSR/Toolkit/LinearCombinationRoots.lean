module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Linear combinations of integrals: constant roots and powers

What `OSR.Toolkit.LinearCombination` needs for results with roots of constants:

* `Laws.root_of_nonneg`, `Laws.pow_of_pos`: a root or a power of a constant with a known sign;
* `Laws.pow_root`: the `n`-th power of a power with the exponent `1 / n`;
* `neg_one_zpow_cases`, `zpow_split`: integer powers of `-1`, and of a quadratic polynomial that
  is, up to constants, the product of two linear ones.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.root_of_nonneg (L : Laws I P) (u : 𝕜) (h : I.lt 0 u ∨ u = 0) : I.rootDefined u 2 :=
  h.elim (fun h => (L.root_of_pos u h).1) fun h => h ▸ L.root_zero

theorem Laws.pow_of_pos (L : Laws I P) {u p : 𝕜} (h : I.lt 0 u) : P.powDefined u p :=
  L.root_pow u p (L.root_of_pos u h).1 (L.root_of_pos u h).2

theorem Laws.pow_root (L : Laws I P) {u p : 𝕜} (h : P.powDefined u p) (n : ℕ) (hn : p * n = 1) :
    P.pow u p ^ n = u := by
  have h1 := (L.alg.mul_int u p n h).2
  rw [Int.cast_natCast, hn, zpow_natCast] at h1
  rw [← h1]
  simpa using L.pow.pow_int u 1

omit [NontriviallyNormedField 𝕜] in
theorem neg_one_zpow_cases [Field 𝕜] (k : ℤ) : (-1 : 𝕜) ^ k = 1 ∨ (-1 : 𝕜) ^ k = -1 :=
  k.even_or_odd.imp Even.neg_one_zpow Odd.neg_one_zpow

omit [NontriviallyNormedField 𝕜] in
theorem zpow_split [Field 𝕜] {c d B U V : 𝕜} (h : c * B = d * (U * V)) (hc : c ≠ 0) (k : ℤ) :
    B ^ k = U ^ k * V ^ k * d ^ k * (c ^ k)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq₀ (zpow_ne_zero k hc), ← mul_zpow, mul_comm B, h, mul_zpow, mul_zpow]
  ring

end OSR.Toolkit
