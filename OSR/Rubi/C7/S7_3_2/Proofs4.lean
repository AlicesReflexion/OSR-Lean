module

public import OSR.Rubi.C7.S7_3_2.Proofs3
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: `arctanh(c x)/x` over ℝ on both sides of 0 (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(x)`, which over ℝ has a value for `x > 0` only. With `ln|x|` the formula
holds at every `x ≠ 0` where the integrand has a value. -/

namespace OSR.Rubi.S7_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule1` over ℝ with `ln|x|` instead of `ln(x)`: it holds on both sides of 0. -/
def rule1_corrected : CRule := {rule1 with
  id := rule1.id ++ "_corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))])))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.var "c") (.var "x"))]))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule1_corrected.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

theorem rule1_corrected_v2fractional_real :
    CRule.HoldsFX rule1_corrected.heads rule1_corrected .real := by
  refine ⟨polyLog_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have pl := PolyLogCalc.real hE
  have hc := ne_of_condF hcs "c" (by simp [rule1_corrected, rule1])
  simp [rule1_corrected, rule1, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom,
    K.pow_neg_one, absDefined_real, ln_abs_real, lnDefined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨ha, hx1⟩ := hF
  have hx := hx1.mono fun v hv => K.ne_of_closed_neg_one hv
  have hx0 := hx.self_of_nhds
  have hu : HasDerivAt (fun v => c * v) (1 * (c * t / t)) t := by
    refine ((hasDerivAt_id' t).const_mul c).congr_deriv ?_
    field_simp
  have hm := ha.mono fun v hv => arctanh_mem_real E _ hv
  have H := polyLog_arctanh pl (arctanh_mem_real E) (a := a) (b := b) (by norm_num) hx0
    (by simp [hc, hx0]) hu ha.self_of_nhds ((Real.hasDerivAt_log hx0).const_mul a)
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · exact ⟨⟨hx, m2⟩, m1⟩
  · ring
  · simp only [mul_inv_rev, neg_mul, Interp.withExt, Interp.real]
    ring

/-- `rule2` over ℝ with `ln|x|` instead of `ln(x)`: it holds on both sides of 0. -/
def rule2_corrected : CRule := {rule2 with
  id := rule2.id ++ "_corrected"
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.int 2) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))]))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rule2_corrected.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

theorem rule2_corrected_v2fractional_real :
    CRule.HoldsFX rule2_corrected.heads rule2_corrected .real := by
  refine ⟨polyLog_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have pl := PolyLogCalc.real hE
  have hc := ne_of_condF hcs "c" (by simp [rule2_corrected, rule2])
  simp [rule2_corrected, rule2, DefinedF, DefinedArgsF, evalF, evalArgsF, pl.head, pl.dom,
    K.pow_neg_one, absDefined_real, ln_abs_real, lnDefined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨hv1, ha⟩, hx1⟩ := hF
  have hx := hx1.mono fun v hv => K.ne_of_closed_neg_one hv
  have hx0 := hx.self_of_nhds
  have ha : ∀ᶠ v in 𝓝 t, (Interp.real.withExt E).fnDefined .arctanh ((c * v)⁻¹) := by
    simpa only [mul_inv_rev] using ha
  have hu : HasDerivAt (fun v => (c * v)⁻¹) ((-1) * ((c * t)⁻¹ / t)) t := by
    refine (((hasDerivAt_id' t).const_mul c).fun_inv (mul_ne_zero hc hx0)).congr_deriv ?_
    field_simp
  have hm := ha.mono fun v hv => arctanh_mem_real E _ hv
  have H := polyLog_arctanh pl (arctanh_mem_real E) (a := a) (b := -b) (by norm_num) hx0
    (by simp [hc, hx0]) hu ha.self_of_nhds ((Real.hasDerivAt_log hx0).const_mul a)
  have m1 := hm.mono fun v hv => hv.1
  have m2 := hm.mono fun v hv => hv.2.1
  refine ⟨?_, (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  · simp only [mul_inv_rev] at m1 m2
    exact ⟨⟨hx, hv1, m2⟩, hv1, m1⟩
  · ring_nf
  · simp only [mul_inv_rev, neg_mul, Interp.withExt, Interp.real]
    ring

end

end OSR.Rubi.S7_3_2
