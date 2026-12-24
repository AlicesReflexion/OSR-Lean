module

public import OSR.Rubi.C4.S4_7_4.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LogarithmDerivatives
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! Variants of rules in section 4.7.4 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S4_7_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule24_source` with a change: ln(u) becomes ln|u|. Without it: the printed result contains
ln(cos(a + b x) + sin(a + b x) + √sin(c + d x)), which has no value over ℝ where that sum is
negative, although the integrand has one. -/
def rule24_source_corrected : CRule := {rule24_source with
  id := rule24_source.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arcsin (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))))) (.pow (.var "d") (.int (-1)))))}

theorem rule24_source_corrected_fractional_real : rule24_source_corrected.HoldsF .real := by
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule24_source_corrected.conditions rule24_source_corrected.body rule24_source_corrected.result
  intro env hcs t hF
  have hcs' : env "b" * env "c" + -(env "a" * env "d") = 0 ∧ env "d" * (env "b")⁻¹ = 2 ∧
      env "b" ≠ 0 := by
    simp [rule24_source, rule24_source_corrected, CondF, rule24_source_corrected, rule24_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] at hcs
    tauto
  obtain ⟨h1, h2, hb⟩ := hcs'
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  have hd : env "d" = 2 * b := by field_simp at h2; linarith
  have hc : env "c" = 2 * a := mul_left_cancel₀ hb (by rw [hd] at h1; linear_combination h1)
  have hs : ∀ᶠ v in 𝓝 t, 0 < Real.sin (2 * (a + b * v)) := hF.mono fun v hv => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    simp [rule24_source_corrected, rule24_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd] at hv
    rw [e]
    exact lt_of_le_of_ne hv.1 fun h => hv.2 (by rw [← h, Real.sqrt_zero])
  have eG : ∀ v, evalF Interp.real PowerExt.real (Function.update env "x" v) rule24_source_corrected.result =
      -Real.arcsin (Real.cos (a + b * v) - Real.sin (a + b * v)) * (2 * b)⁻¹ +
        Real.log (Real.cos (a + b * v) + Real.sin (a + b * v) + √(Real.sin (2 * (a + b * v)))) *
          (2 * b)⁻¹ := fun v => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e]
    simp [rule24_source_corrected, rule24_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg]
  have eF : evalF Interp.real PowerExt.real (Function.update env "x" t) rule24_source_corrected.body =
      Real.cos (a + b * t) * (√(Real.sin (2 * (a + b * t))))⁻¹ := by
    have e : 2 * (a + b * t) = 2 * a + 2 * b * t := by ring
    rw [e]
    simp [rule24_source_corrected, rule24_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd, ea, eb]
  refine ⟨hs.mono fun v hv => ?_, ?_⟩
  · have h3 := (hasDerivAt_log_cos_add_sin hv).1
    have h4 : -1 ≤ Real.cos (a + b * v) - Real.sin (a + b * v) ∧
        Real.cos (a + b * v) - Real.sin (a + b * v) ≤ 1 := by
      refine abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_)
      rw [Real.sin_two_mul] at hv
      nlinarith [Real.sin_sq_add_cos_sq (a + b * v)]
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e] at h3 hv
    simp [rule24_source_corrected, rule24_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg] at h3 h4 ⊢
    exact ⟨⟨h4, hb⟩, ⟨hv.le, h3⟩, hb⟩
  · have dp : HasDerivAt (fun v => a + b * v) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have ht := hs.self_of_nhds
    simp only [eG]
    rw [eF]
    refine ((((hasDerivAt_arcsin_cos_sub_sin ht).comp t dp).neg.mul_const (2 * b)⁻¹).add
      (((hasDerivAt_log_cos_add_sin ht).2.comp t dp).mul_const (2 * b)⁻¹)).congr_deriv ?_
    field_simp
    ring

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule25_source` with a change: ln(u) becomes ln|u|. Without it: the printed result contains
ln(cos(a + b x) + sin(a + b x) + √sin(c + d x)), which has no value over ℝ where that sum is
negative, although the integrand has one. -/
def rule25_source_corrected : CRule := {rule25_source with
  id := rule25_source.id ++ "_corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .arcsin (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .add (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)))))) (.pow (.var "d") (.int (-1)))))}

theorem rule25_source_corrected_fractional_real : rule25_source_corrected.HoldsF .real := by
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule25_source_corrected.conditions rule25_source_corrected.body rule25_source_corrected.result
  intro env hcs t hF
  have hcs' : env "b" * env "c" + -(env "a" * env "d") = 0 ∧ env "d" * (env "b")⁻¹ = 2 ∧
      env "b" ≠ 0 := by
    simp [rule25_source, rule25_source_corrected, CondF, rule25_source_corrected, rule25_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] at hcs
    tauto
  obtain ⟨h1, h2, hb⟩ := hcs'
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  have hd : env "d" = 2 * b := by field_simp at h2; linarith
  have hc : env "c" = 2 * a := mul_left_cancel₀ hb (by rw [hd] at h1; linear_combination h1)
  have hs : ∀ᶠ v in 𝓝 t, 0 < Real.sin (2 * (a + b * v)) := hF.mono fun v hv => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    simp [rule25_source_corrected, rule25_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd] at hv
    rw [e]
    exact lt_of_le_of_ne hv.1 fun h => hv.2 (by rw [← h, Real.sqrt_zero])
  have eG : ∀ v, evalF Interp.real PowerExt.real (Function.update env "x" v) rule25_source_corrected.result =
      -Real.arcsin (Real.cos (a + b * v) - Real.sin (a + b * v)) * (2 * b)⁻¹ -
        Real.log (Real.cos (a + b * v) + Real.sin (a + b * v) + √(Real.sin (2 * (a + b * v)))) *
          (2 * b)⁻¹ := fun v => by
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e]
    simp [rule25_source_corrected, rule25_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg]
  have eF : evalF Interp.real PowerExt.real (Function.update env "x" t) rule25_source_corrected.body =
      Real.sin (a + b * t) * (√(Real.sin (2 * (a + b * t))))⁻¹ := by
    have e : 2 * (a + b * t) = 2 * a + 2 * b * t := by ring
    rw [e]
    simp [rule25_source_corrected, rule25_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd, ea, eb]
  refine ⟨hs.mono fun v hv => ?_, ?_⟩
  · have h3 := (hasDerivAt_log_cos_add_sin hv).1
    have h4 : -1 ≤ Real.cos (a + b * v) - Real.sin (a + b * v) ∧
        Real.cos (a + b * v) - Real.sin (a + b * v) ≤ 1 := by
      refine abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_)
      rw [Real.sin_two_mul] at hv
      nlinarith [Real.sin_sq_add_cos_sq (a + b * v)]
    have e : 2 * (a + b * v) = 2 * a + 2 * b * v := by ring
    rw [e] at h3 hv
    simp [rule25_source_corrected, rule25_source, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, hc, hd, ea, eb, sub_eq_add_neg] at h3 h4 ⊢
    exact ⟨⟨h4, hb⟩, ⟨hv.le, h3⟩, hb⟩
  · have dp : HasDerivAt (fun v => a + b * v) b t := by
      simpa using ((hasDerivAt_id' t).const_mul b).const_add a
    have ht := hs.self_of_nhds
    simp only [eG]
    rw [eF]
    refine ((((hasDerivAt_arcsin_cos_sub_sin ht).comp t dp).neg.mul_const (2 * b)⁻¹).sub
      (((hasDerivAt_log_cos_add_sin ht).2.comp t dp).mul_const (2 * b)⁻¹)).congr_deriv ?_
    field_simp
    ring

end OSR.Rubi.S4_7_4
