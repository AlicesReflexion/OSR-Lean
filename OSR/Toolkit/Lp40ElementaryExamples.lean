module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_10.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp40ElementaryExamples
public import OSR.Toolkit.Lp40Elementary
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp40ElementaryExamples_iZeroreal _root_.OSR.Toolkit.lp40ElementaryExamples_iZerocomplex _root_.OSR.Toolkit.lp40ElementaryExamples_iTworeal _root_.OSR.Toolkit.lp40ElementaryExamples_iTwocomplex _root_.OSR.Toolkit.lp40ElementaryExamples_iOnereal _root_.OSR.Toolkit.lp40ElementaryExamples_iOnecomplex _root_.OSR.Toolkit.lp40ElementaryExamples_iNegreal _root_.OSR.Toolkit.lp40ElementaryExamples_iNegcomplex
open OSR OSR.Calculus Filter Topology

def lp40ElementaryExamples_Admits {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule)
    (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions, c.Holds I env) ∧ ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body

end

section
attribute [local simp] _root_.OSR.Toolkit.lp40ElementaryExamples_iZeroreal _root_.OSR.Toolkit.lp40ElementaryExamples_iZerocomplex _root_.OSR.Toolkit.lp40ElementaryExamples_iTworeal _root_.OSR.Toolkit.lp40ElementaryExamples_iTwocomplex _root_.OSR.Toolkit.lp40ElementaryExamples_iOnereal _root_.OSR.Toolkit.lp40ElementaryExamples_iOnecomplex _root_.OSR.Toolkit.lp40ElementaryExamples_iNegreal _root_.OSR.Toolkit.lp40ElementaryExamples_iNegcomplex
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem r4113c18_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_1_1_3.rule18 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_1_3.rule18, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_1_3.rule18, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4131c22_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_1_3_1.rule22 env t := by
  let env : String → ℝ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_3_1.rule22, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_3_1.rule22, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4110c14_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_1_10.rule14 env t := by
  let env : String → ℝ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_10.rule14, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_10.rule14, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4342c22_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_3_4_2.rule22 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "n" ∨ s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_3_4_2.rule22, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_3_4_2.rule22, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4342c23_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_3_4_2.rule23 env t := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "n" ∨ s = "e" ∨ s = "f" then 0 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_3_4_2.rule23, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_3_4_2.rule23, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4514c6_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_5_1_4.rule6 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_5_1_4.rule6, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_5_1_4.rule6, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4514c16_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_5_1_4.rule16 env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/2 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_5_1_4.rule16, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_5_1_4.rule16, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4522c17_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real Rubi.S4_5_2_2.rule17 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_5_2_2.rule17, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_5_2_2.rule17, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4542c35_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real r4542c35 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c35, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c35, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4542c36_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real r4542c36 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c36, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c36, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4542c37_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real r4542c37 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c37, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c37, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4542c38_real_applies : ∃ (env : String → ℝ) (t : ℝ), lp40ElementaryExamples_Admits .real r4542c38 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [r4542c38, Cond.Holds, Defined, eval, env, Interp.real]
  · apply Eventually.of_forall
    intro v
    norm_num [r4542c38, Defined, eval, env, Interp.real, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4113c18_complex_applies : ∃ (env : String → ℂ) (t : ℂ), lp40ElementaryExamples_Admits .complex Rubi.S4_1_1_3.rule18 env t := by
  let env : String → ℂ := fun s => if s = "e" then ((Real.pi/4 : ℝ):ℂ) else if s = "f" then 0 else if s = "a" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_1_3.rule18, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_1_3.rule18, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']
    rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_tan]
    norm_num [Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem r4131c22_complex_applies : ∃ (env : String → ℂ) (t : ℂ), lp40ElementaryExamples_Admits .complex Rubi.S4_1_3_1.rule22 env t := by
  let env : String → ℂ := fun s => if s = "c" then 2 else 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_3_1.rule22, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_3_1.rule22, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

theorem r4110c14_complex_applies : ∃ (env : String → ℂ) (t : ℂ), lp40ElementaryExamples_Admits .complex Rubi.S4_1_10.rule14 env t := by
  let env : String → ℂ := fun _ => 1
  refine ⟨env, 0, ?_, ?_⟩
  · norm_num [Rubi.S4_1_10.rule14, Cond.Holds, Defined, eval, env, Interp.complex]
  · apply Eventually.of_forall
    intro v
    norm_num [Rubi.S4_1_10.rule14, Defined, eval, env, Interp.complex, Fn.csc, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_tan, Real.sqrt_ne_zero']

end

end OSR.Toolkit
