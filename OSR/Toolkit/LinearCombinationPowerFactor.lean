module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Linear combinations of integrals: a power taken out of a sum

`a u^r + b u^s + … = u^r (a + b u^(s - r) + …)` wherever `u^r` and `u^s` have a value, and for an
integer `p` the power `u^(p r)` comes out of the `p`-th power of the sum.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `u^s = u^r u^(s - r)`. -/
theorem Laws.pow_split (L : Laws I P) {u r s : 𝕜} (hr : P.powDefined u r) (hs : P.powDefined u s) :
    P.powDefined u (s + -1 * r) ∧ P.pow u s = P.pow u r * P.pow u (s + -1 * r) := by
  have h := L.alg.combo L.pow (-1) 1 0 (s + -1 * r) hr hs (by push_cast; ring)
  have h0 := L.alg.ne_zero _ _ hr
  refine ⟨h.1, ?_⟩
  rw [h.2, zpow_neg_one, zpow_one, zpow_zero, mul_one, mul_inv_cancel_left₀ h0]

/-- `u^r u^(-r) = 1`. -/
theorem Laws.pow_opposite (L : Laws I P) {u r : 𝕜} (hr : P.powDefined u r) :
    P.powDefined u (-1 * r) ∧ P.pow u r * P.pow u (-1 * r) = 1 := by
  have h := L.alg.combo L.pow (-1) 0 0 (-1 * r) hr hr (by push_cast; ring)
  have h0 := L.alg.ne_zero _ _ hr
  refine ⟨h.1, ?_⟩
  rw [h.2, zpow_neg_one, zpow_zero, zpow_zero, mul_one, mul_one, mul_inv_cancel₀ h0]

/-- `(u^r w)^p = u^(p r) w^p` for an integer `p`. -/
theorem Laws.pow_factor (L : Laws I P) {u r p w v : 𝕜} (hp : ∃ k : ℤ, p = k)
    (hr : P.powDefined u r) (hv : P.powDefined v p) (e : v = P.pow u r * w) :
    P.powDefined u (p * r) ∧ P.powDefined w p ∧ P.pow u (p * r) * P.pow w p = P.pow v p := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨h1, h2⟩ := L.alg.mul_int u r k hr
  have h3 : w ≠ 0 := right_ne_zero_of_mul (e ▸ L.pow.ne_zero _ _ hv)
  rw [mul_comm (k : 𝕜) r]
  refine ⟨h1, L.pow.int_defined _ _ h3, ?_⟩
  rw [h2, L.pow.pow_int, L.pow.pow_int, e, mul_zpow]

end OSR.Toolkit
