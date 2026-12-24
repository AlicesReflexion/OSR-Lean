module

public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-! # A quadratic polynomial of a function that varies -/

namespace OSR.Toolkit

open Filter Topology

/-- `b y + c y ^ 2` varies with a `y` that varies. -/
theorem varies_quadratic {t b c : ℂ} {y : ℂ → ℂ} (hy : Varies t y)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ y v) (hb : b ≠ 0 ∨ c ≠ 0) :
    Varies t fun v => b * y v + c * y v ^ 2 := by
  have h0 : ∀ᶠ v in 𝓝[≠] t, b + 2 * c * y v ≠ 0 := by
    by_cases hc : c = 0
    · exact .of_forall fun v => by simpa [hc] using hb.resolve_right (not_not.2 hc)
    · filter_upwards [eventually_ne_of_nonconstant hd (hy.not_const _) (-b / (2 * c))] with v hv h
      exact hv (by field_simp; linear_combination h)
  obtain ⟨y', h⟩ := hy
  refine ⟨fun v => (b + 2 * c * y v) * y' v, ?_⟩
  filter_upwards [h, h0] with v hv h1
  refine ⟨((hv.1.const_mul b).add ((hv.1.fun_pow 2).const_mul c)).congr_deriv ?_, mul_ne_zero h1 hv.2⟩
  push_cast
  ring

/-- `1 + y ^ 2` varies with a `y` that varies. -/
theorem varies_one_add_sq {t : ℂ} {y : ℂ → ℂ} (hy : Varies t y)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ y v) : Varies t fun v => 1 + y v ^ 2 :=
  ((varies_quadratic (b := 0) (c := 1) hy hd (.inr one_ne_zero)).const_add 1).congr
    fun v => by ring

end OSR.Toolkit
