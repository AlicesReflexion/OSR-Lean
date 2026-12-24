module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # The exponential of a multiple of arccoth w

RUBI writes arccoth w as `arctanh (w⁻¹)`.  Where `(w - 1) ^ (n / 2)` has a value, the exponential of
`n arccoth w` is `(1 + w) ^ (n / 2) / (w - 1) ^ (n / 2)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem FunLaws.exp_arccoth (L : FunLaws I P) (J : PowerIdentities I P)
    {w n : 𝕜} (w0 : w ≠ 0) (h : I.fnDefined .arctanh w⁻¹) (h1 : P.powDefined (-1 + w) (n * 2⁻¹)) :
    P.powDefined w (n * 2⁻¹) ∧ P.powDefined (1 + w) (n * 2⁻¹) ∧
      P.powDefined (1 + w⁻¹) (n * 2⁻¹) ∧
      P.powDefined (w * (1 + w)⁻¹) (n * 2⁻¹) ∧ P.powDefined ((1 + w) * w⁻¹) (n * 2⁻¹) ∧
      P.pow (w * (1 + w)⁻¹) (n * 2⁻¹) * P.pow ((1 + w) * w⁻¹) (n * 2⁻¹) = 1 ∧
      P.pow w (n * 2⁻¹) * P.pow (1 + w⁻¹) (n * 2⁻¹) = P.pow (1 + w) (n * 2⁻¹) ∧
      I.exp (n * I.fn .arctanh w⁻¹) =
        P.pow (1 + w) (n * 2⁻¹) * (P.pow (-1 + w) (n * 2⁻¹))⁻¹ := by
  obtain ⟨d1, d2, d3, e⟩ := L.exp_arctanh_half n h
  have k1 : (1 + w⁻¹) = (1 + w) * w⁻¹ := by field_simp; ring
  have k2 : (1 + -w⁻¹) = (-1 + w) * w⁻¹ := by field_simp; ring
  have w1 : 1 + w ≠ 0 := fun h => L.pow.ne_zero _ _ d1 (by rw [k1, h, zero_mul])
  have hw : P.powDefined w (n * 2⁻¹) := by
    have := J.shift 1 (-1 + w) _ J.one h1 (by simpa using w0)
    simpa using this
  have hv := J.shift 1 w _ J.one hw w1
  have q1 := J.quot 1 (-1 + w) (n * 2⁻¹) J.one h1 (by simpa using hw)
  rw [add_neg_cancel_left, ← k2] at q1
  have q2 := J.quot 1 w (n * 2⁻¹) J.one hw hv
  have n1 := L.pow_ne hw
  have n2 := L.pow_ne hv
  have n3 := L.pow_ne h1
  have q4 : P.pow (1 + w⁻¹) (n * 2⁻¹) * P.pow (w * (1 + w)⁻¹) (n * 2⁻¹) = 1 := by
    have m := (J.inv _ _ q2.1).2
    have i : (w * (1 + w)⁻¹)⁻¹ = 1 + w⁻¹ := by rw [mul_inv, inv_inv, k1, mul_comm]
    rw [i, L.pow_neg d1] at m
    rw [← m, mul_inv_cancel₀ (L.pow_ne d1)]
  refine ⟨hw, hv, d1, q2.1, k1 ▸ d1, by rw [← k1, mul_comm]; exact q4, ?_, ?_⟩
  · rw [q2.2] at q4
    generalize P.pow (1 + w⁻¹) (n * 2⁻¹) = A, P.pow w (n * 2⁻¹) = W,
      P.pow (1 + w) (n * 2⁻¹) = V at *
    field_simp at q4
    rw [mul_comm]
    exact q4
  · rw [e, q1.2]
    rw [q2.2] at q4
    generalize P.pow (1 + w⁻¹) (n * 2⁻¹) = A, P.pow w (n * 2⁻¹) = W,
      P.pow (1 + w) (n * 2⁻¹) = V, P.pow (-1 + w) (n * 2⁻¹) = U at *
    field_simp at q4 ⊢
    exact q4

end OSR.Toolkit
