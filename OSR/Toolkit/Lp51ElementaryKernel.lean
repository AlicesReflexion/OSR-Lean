module

public import OSR.Calculus
public import OSR.Export
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp51ElementaryKernel
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp51ElementaryKernel_intZ _root_.OSR.Toolkit.lp51ElementaryKernel_intTh _root_.OSR.Toolkit.lp51ElementaryKernel_intT _root_.OSR.Toolkit.lp51ElementaryKernel_intS _root_.OSR.Toolkit.lp51ElementaryKernel_intO _root_.OSR.Toolkit.lp51ElementaryKernel_intM6 _root_.OSR.Toolkit.lp51ElementaryKernel_intM4 _root_.OSR.Toolkit.lp51ElementaryKernel_intM3 _root_.OSR.Toolkit.lp51ElementaryKernel_intM2 _root_.OSR.Toolkit.lp51ElementaryKernel_intM1 _root_.OSR.Toolkit.lp51ElementaryKernel_intF _root_.OSR.Toolkit.lp51ElementaryKernel_cintZ _root_.OSR.Toolkit.lp51ElementaryKernel_cintTh _root_.OSR.Toolkit.lp51ElementaryKernel_cintT _root_.OSR.Toolkit.lp51ElementaryKernel_cintS _root_.OSR.Toolkit.lp51ElementaryKernel_cintO _root_.OSR.Toolkit.lp51ElementaryKernel_cintM6 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM4 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM3 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM2 _root_.OSR.Toolkit.lp51ElementaryKernel_cintM1 _root_.OSR.Toolkit.lp51ElementaryKernel_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem lp51ElementaryKernel_threeHalves : intValue? ((3:ℝ)/2)=none := by
  rcases h : intValue? ((3:ℝ)/2) with _ | k
  · rfl
  · have eq := (intValue?_eq _ _).1 h
    have e : (2:ℝ)*(k:ℝ)=3 := by linarith
    have i : (2:ℤ)*k=3 := by exact_mod_cast e
    omega

def lp51ElementaryKernel_AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0

/-- The residual has a literal 3/2 exponent for every environment. -/
theorem r4142c34_residual_undefined (env:String → ℝ) (t:ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) Rubi.S4_1_4_2.rule34.integrals[0]!.2 := by
  norm_num [Rubi.S4_1_4_2.rule34,Defined,eval,Interp.real,lp51ElementaryKernel_threeHalves,div_eq_mul_inv]

/-- The residual has a literal 3/2 exponent for every environment. -/
theorem r4512c67_residual_undefined (env:String → ℝ) (t:ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) Rubi.S4_5_1_2.rule67.integrals[0]!.2 := by
  norm_num [Rubi.S4_5_1_2.rule67,Defined,eval,Interp.real,lp51ElementaryKernel_threeHalves,div_eq_mul_inv]

end

end OSR.Toolkit
