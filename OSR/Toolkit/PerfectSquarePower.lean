module

public import OSR.FractionalPower.Toolkit

/-!
An integer power of a quadratic with discriminant `0`: if `b ^ 2 = 4 a c` and `c ≠ 0`, then
`(a + b x + c x ^ 2) ^ k = c ^ (-k) (b / 2 + c x) ^ (2 k)`.
-/

@[expose] public section

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The power of the linear factor is defined where the power of the quadratic is, and gives it. -/
theorem perfectSquare_pow {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {a b c : 𝕜} (k : ℤ)
    (h : b ^ 2 + -(4 * a * c) = 0) (hc : c ≠ 0) (x : 𝕜)
    (hx : P.powDefined (a + b * x + c * x ^ 2) k) :
    P.powDefined (b * 2⁻¹ + c * x) (2 * k) ∧
      P.pow (a + b * x + c * x ^ 2) k =
        (P.pow c k)⁻¹ * P.pow (b * 2⁻¹ + c * x) (2 * k) := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hs : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    field_simp
    linear_combination -h
  have hq := K.ne_zero _ _ hx
  have hl : b * 2⁻¹ + c * x ≠ 0 := fun h0 => hq (by rw [hs, h0]; simp)
  rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨K.int_defined _ _ hl, ?_⟩
  rw [K.pow_int, K.pow_int, K.pow_int, hs, mul_zpow, inv_zpow, zpow_mul, zpow_ofNat]

end OSR.Toolkit
