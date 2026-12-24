module

public import OSR.Rubi.C7.S7_3_7.Stated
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

/-! Variants of rules in section 7.3.7 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S7_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule19` with a change: ln(u) becomes ln|u|. Without it: the printed result contains
ln(arctanh(c x/√(a + b x²))), which has no value over ℝ where x/c is negative, although the
integrand has one. -/
def rule19_corrected : CRule := {rule19 with
  id := rule19.id ++ "_corrected"
  offCutComplex := []
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .abs
    (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add
      (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))))}

theorem rule19_corrected_fractional_real : rule19_corrected.HoldsF .real := by
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule19_corrected.conditions rule19_corrected.body rule19_corrected.result
  intro env hcs t hF
  have hb : env "b" = env "c" ^ 2 := by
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
      Real.artanh (env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹) ≠ 0 ∧
      -1 < env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹ ∧
        env "c" * v * (√(env "a" + env "b" * v ^ 2))⁻¹ < 1 := hF.mono fun v hv => by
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
  have dA := hasDerivAt_artanh_ratio hb ht.1 ht.2.2.1 ht.2.2.2
  refine ⟨hN.mono fun v hv => ?_, ?_⟩
  · have h1 := (Real.sqrt_pos.2 hv.1).ne'
    simp [rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb, ec] at hv ⊢
    have := hv.1.le
    tauto
  · have h2 := (dA.log ht.2.1).const_mul c⁻¹
    simp [rule19_corrected, rule19, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs, ea, eb, ec] at h2 ⊢
    refine h2.congr_deriv ?_
    field_simp

end OSR.Rubi.S7_3_7
