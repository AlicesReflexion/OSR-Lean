module

public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LogarithmDerivatives
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! Variants of rules in section 5.3.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule16` with a change: ln(x) becomes ln|x|, in the result and in the integral that remains.
Without it: the printed result contains ln(x), which has no value over ℝ where x is negative,
although the integrand has one. -/
def rule16_corrected : CRule := {rule16 with
  id := rule16.id ++ "_corrected"
  offCutComplex := []
  result := (.app2 .add (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.var "c") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]}

theorem rule16_corrected_fractional_real : rule16_corrected.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule16_corrected.conditions rule16_corrected.body rule16_corrected.result
    rule16_corrected.integrals
  intro env hcs t hF
  have hb : env "b" + env "c" ^ 2 = 0 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [CondF, rule16_corrected, rule16, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using this
  have hN : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b" * v ^ 2 ∧
      env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹ ≠ 0 ∧ v ≠ 0 := hF.mono fun v hv => by
    simp [rule16_corrected, rule16, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] at hv ⊢
    have h1 : ¬√(env "a" + env "b" * v ^ 2) = 0 := by tauto
    have h2 := arg_pos_of_sqrt_ne h1
    tauto
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  have dA := hasDerivAt_arctan_inv_ratio hb ht.1 ht.2.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hN.mono fun v hv => ?_, ?_⟩⟩
  · simp only [rule16_corrected, List.mem_singleton] at hi
    subst hi
    refine hN.mono fun v hv => ?_
    have h1 := (Real.sqrt_pos.2 hv.1).ne'
    simp [rule16_corrected, rule16, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb]
    exact ⟨hv.2.2, hv.1.le, h1⟩
  · have h1 := (Real.sqrt_pos.2 hv.1).ne'
    have h2 := hv.2.1
    simp [rule16_corrected, rule16, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb, ec] at h2 ⊢
    have := hv.1.le
    have := hv.2.2
    tauto
  · have h1 := hΦ _ (List.mem_singleton.2 rfl)
    have h2 := (dA.mul (Real.hasDerivAt_log ht.2.2)).add (h1.const_mul c)
    simp [rule16_corrected, rule16, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb, ec] at h2 ⊢
    refine h2.congr_deriv ?_
    ring

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule19` with a change: ln(u) becomes ln|u|. Without it: the printed result contains ln(arctan(c
x/√(a + b x²))), which has no value over ℝ where x/c is negative, although the integrand has one. -/
def rule19_corrected : CRule := {rule19 with
  id := rule19.id ++ "_corrected"
  offCutComplex := []
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .abs
    (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))))}

theorem rule19_corrected_fractional_real : rule19_corrected.HoldsF .real := by
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule19_corrected.conditions rule19_corrected.body rule19_corrected.result
  intro env hcs t hF
  have hb : env "b" + env "c" ^ 2 = 0 := by
    have := hcs _ (List.mem_of_getElem? (i := 0) rfl)
    simpa [CondF, rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using this
  have hc : env "c" ≠ 0 := by
    rintro h
    simp [CondF, rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, h] at hcs
  have hN : ∀ᶠ v in 𝓝 t, 0 < env "a" + env "b" * v ^ 2 ∧
      Real.arctan (env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹) ≠ 0 := hF.mono fun v hv => by
    simp [rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] at hv ⊢
    have h1 : ¬√(env "a" + env "b" * v ^ 2) = 0 := by tauto
    have h2 := arg_pos_of_sqrt_ne h1
    tauto
  generalize ea : env "a" = a at *
  generalize eb : env "b" = b at *
  generalize ec : env "c" = c at *
  have ht := hN.self_of_nhds
  have dA := hasDerivAt_arctan_ratio hb ht.1
  refine ⟨hN.mono fun v hv => ?_, ?_⟩
  · have h1 := (Real.sqrt_pos.2 hv.1).ne'
    simp [rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb, ec] at hv ⊢
    have := hv.1.le
    tauto
  · have h2 := (dA.log ht.2).const_mul c⁻¹
    simp [rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb, ec] at h2 ⊢
    refine h2.congr_deriv ?_
    field_simp

end OSR.Rubi.S5_3_7
