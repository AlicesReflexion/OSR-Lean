module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C2.S2_3.Proofs3
public import OSR.Rubi.C3.S3_1_5.Proofs1
public import OSR.Rubi.C3.S3_2_2.Proofs
public import OSR.Rubi.C3.S3_5.Proofs2
public import OSR.Rubi.C6.S6_1_11.Proofs
public import OSR.Rubi.C6.S6_1_12.Proofs2
public import OSR.Rubi.C6.S6_7_8.Proofs1
public import OSR.Rule
public import OSR.Toolkit.Hyperbolic
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def nextMiscWitnesses_Admissible {K : Type} [NontriviallyNormedField K] (I : Interp K) (R : CRule) : Prop :=
  ∃ env : String → K, (∀ g ∈ R.conditions, g.Holds I env) ∧
    ∃ t : K, ∀ᶠ w in 𝓝 t, Defined I (Function.update env "x" w) R.body

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem rubi23r54Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S2_3.rule65_nondegenerate := by
  let env : String → ℝ := fun s => if s = "d" ∨ s = "p" ∨ s = "F" ∨ s = "G" ∨ s = "H" ∨ s = "h" ∨ s = "t" ∨ s = "r" ∨ s = "f" ∨ s = "a" ∨ s = "b" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S2_3.rule65_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S2_3.rule65_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi23r54Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex Rubi.S2_3.rule65_nondegenerate := by
  let env : String → ℂ := fun s => if s = "d" ∨ s = "p" ∨ s = "F" ∨ s = "G" ∨ s = "H" ∨ s = "h" ∨ s = "t" ∨ s = "r" ∨ s = "f" ∨ s = "a" ∨ s = "b" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S2_3.rule65_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [Rubi.S2_3.rule65_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

theorem rubi315r1Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S3_1_5.rule1_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "A" ∨ s = "B" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_1_5.rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S3_1_5.rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi322r16Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S3_2_2.rule18_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "h" ∨ s = "f" ∨ s = "n" ∨ s = "m" ∨ s = "p" ∨ s = "A" ∨ s = "B" ∨ s = "e" then (1) else if s = "g" then (2) else if s = "mn" then (-1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_2_2.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S3_2_2.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi322r16Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex Rubi.S3_2_2.rule18_nondegenerate := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "h" ∨ s = "f" ∨ s = "n" ∨ s = "m" ∨ s = "p" ∨ s = "A" ∨ s = "B" ∨ s = "e" then (1) else if s = "g" then (2) else if s = "mn" then (-1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_2_2.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [Rubi.S3_2_2.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

theorem rubi322r17Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S3_2_2.rule19_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "h" ∨ s = "f" ∨ s = "n" ∨ s = "m" ∨ s = "p" ∨ s = "A" ∨ s = "B" ∨ s = "e" then (1) else if s = "g" then (2) else if s = "mn" then (-1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_2_2.rule19_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S3_2_2.rule19_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi322r1Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S3_2_2.rule1_nondegenerate := by
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "g" ∨ s = "i" ∨ s = "c" ∨ s = "h" ∨ s = "A" ∨ s = "B" ∨ s = "e" ∨ s = "n" then (1) else if s = "mn" then (-1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_2_2.rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S3_2_2.rule1_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi322r2Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S3_2_2.rule2_nondegenerate := by
  let env : String → ℝ := fun s => if s = "b" ∨ s = "d" ∨ s = "g" ∨ s = "i" ∨ s = "c" ∨ s = "h" ∨ s = "A" ∨ s = "B" ∨ s = "e" ∨ s = "n" then (1) else if s = "mn" then (-1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_2_2.rule2_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S3_2_2.rule2_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi35r20Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S3_5.rule27_nondegenerate := by
  let env : String → ℝ := fun s => if s = "b" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "q" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_5.rule27_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S3_5.rule27_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi35r20Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex Rubi.S3_5.rule27_nondegenerate := by
  let env : String → ℂ := fun s => if s = "b" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "q" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S3_5.rule27_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [Rubi.S3_5.rule27_nondegenerate, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

theorem rubi6111r13Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_1_11.rule13_nondegenerate := by
  let env : String → ℝ := fun s => if s = "n" ∨ s = "b" ∨ s = "e" ∨ s = "a" ∨ s = "c" ∨ s = "d" then (1) else if s = "p" then (-2) else 0
  have iN2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_1_11.rule13_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN2, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_1_11.rule13_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN2, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi6111r14Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_1_11.rule14_nondegenerate := by
  let env : String → ℝ := fun s => if s = "n" ∨ s = "b" ∨ s = "e" ∨ s = "a" ∨ s = "c" ∨ s = "d" then (1) else if s = "p" then (-2) else 0
  have iN2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).mpr (by norm_num)
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_1_11.rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN2, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_1_11.rule14_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN2, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi6112r41Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_1_12.rule45_nondegenerate := by
  let env : String → ℝ := fun s => if s = "n" ∨ s = "b" ∨ s = "m" ∨ s = "a" then (1) else if s = "p" then (-3) else 0
  have iN3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_1_12.rule45_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN3, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    have hs := (Real.sinh_pos_iff.mpr hp).ne'
    verifyWitness (norm_num [Rubi.S6_1_12.rule45_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN3, iN1, i0, i1, i2, hw.ne', hp.ne', hs, hcne])

theorem rubi6112r42Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_1_12.rule46_nondegenerate := by
  let env : String → ℝ := fun s => if s = "n" ∨ s = "b" ∨ s = "m" ∨ s = "a" then (1) else if s = "p" then (-3) else 0
  have iN3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).mpr (by norm_num)
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_1_12.rule46_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN3, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_1_12.rule46_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN3, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi678r13Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real rubi678r13Nondeg := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi678r13Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex rubi678r13Nondeg := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [rubi678r13Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

theorem rubi678r14Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real rubi678r14Nondeg := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi678r14Nondeg_admissible_complex : nextMiscWitnesses_Admissible Interp.complex rubi678r14Nondeg := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [rubi678r14Nondeg, Cond.Holds, Defined, eval, Interp.complex, env, iN1, i0, i1, i2, hw, hu]

theorem rubi678r15Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_7_8.rule17_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" then (1) else if s = "p" then (2) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_7_8.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_7_8.rule17_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem rubi678r16Nondeg_admissible_real : nextMiscWitnesses_Admissible Interp.real Rubi.S6_7_8.rule18_nondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" then (1) else if s = "p" then (2) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.S6_7_8.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.S6_7_8.rule18_nondegenerate, Cond.Holds, Defined, eval, Interp.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

end OSR.Toolkit
