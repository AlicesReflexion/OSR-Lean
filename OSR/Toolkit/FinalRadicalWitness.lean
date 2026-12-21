module

public import OSR.Handoff.FinalRadicalChart
public import OSR.Handoff.FinalRadicalDouble
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_1_1.Proofs1
public import OSR.Rubi.C4.S4_1_2_1.Proofs2
public import OSR.Rule
public import OSR.Toolkit.FinalAlgWitness
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi4111r16Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S4_1_1_1.rule18_nondegenerate env 0 := by
  let env : String → ℝ := fun k => if k="c" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S4_1_1_1.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.S4_1_1_1.rule18_nondegenerate, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem r40_admits : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S4_1_2_1.rule40_nondegenerate_proposal env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S4_1_2_1.rule40_nondegenerate_proposal,rubi4121r40Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.S4_1_2_1.rule40_nondegenerate_proposal,rubi4121r40Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem r42_admits : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S4_1_2_1.rule42_nondegenerate_proposal env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S4_1_2_1.rule42_nondegenerate_proposal,rubi4121r42Nondeg, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.S4_1_2_1.rule42_nondegenerate_proposal,rubi4121r42Nondeg, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

theorem rubi4121r49Nondeg_real_admissible : ∃ env : String → ℝ, finalAlgWitness_Admits Interp.real Rubi.S4_1_2_1.rule49_nondegenerate env 0 := by
  let env : String → ℝ := fun k => if k="c" then 2 else if k="d" ∨ k="e" then 0 else 1
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.S4_1_2_1.rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, i2, im]
  · have hp : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1 + Real.sin x :=
      (continuous_const.add Real.continuous_sin).continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < 1+Real.sin 0))
    filter_upwards [hp] with x hx
    have sn := (Real.sqrt_pos.mpr hx).ne'
    have nonneg := hx.le
    rnorm [Rubi.S4_1_2_1.rule49_nondegenerate, Defined, eval, Interp.real, env, i2, im, sn, nonneg]

end

end OSR.Toolkit
