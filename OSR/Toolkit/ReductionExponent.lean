module

public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Bases of exponents that are linear or quadratic in the variable

For `Laws.reduction_exp`: where `F^(a + b x + c x²)` is defined around a point and the exponent is
not constant, `ln F` and all powers of `F` are defined.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem ExpBase.defined [CharZero 𝕜] (K : ExpBase I P) (F a b c t : 𝕜)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (a + b * v + c * v ^ 2)) (hbc : b ≠ 0 ∨ c ≠ 0) :
    I.lnDefined F ∧ ∀ p, P.powDefined F p := by
  have d1 : ∀ v, HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * v) v := fun v => by
    have := (((hasDerivAt_id v).const_mul b).const_add a).add
      (((hasDerivAt_id v).pow 2).const_mul c)
    exact this.congr_deriv (by simp; ring)
  have d2 : HasDerivAt (fun v => b + 2 * c * v) (2 * c) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * c)).const_add b
  by_cases h0 : b + 2 * c * t = 0
  · have hc : c ≠ 0 := by
      rintro rfl
      exact hbc.elim (fun hb => hb (by simpa using h0)) fun hc => hc rfl
    obtain ⟨h1, h2⟩ := K.of_deriv_two (Eventually.of_forall d1) d2
      (mul_ne_zero two_ne_zero hc) h
    exact ⟨h1, fun p => (h2 p).1⟩
  · obtain ⟨h1, h2⟩ := K.of_deriv (d1 t) h0 h
    exact ⟨h1, fun p => (h2 p).1⟩

end OSR.Toolkit
