module

public import OSR.Calculus
public import OSR.Export
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp51ElementaryTangent
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp51ElementaryTangent_intZ _root_.OSR.Toolkit.lp51ElementaryTangent_intTh _root_.OSR.Toolkit.lp51ElementaryTangent_intT _root_.OSR.Toolkit.lp51ElementaryTangent_intS _root_.OSR.Toolkit.lp51ElementaryTangent_intO _root_.OSR.Toolkit.lp51ElementaryTangent_intM6 _root_.OSR.Toolkit.lp51ElementaryTangent_intM4 _root_.OSR.Toolkit.lp51ElementaryTangent_intM3 _root_.OSR.Toolkit.lp51ElementaryTangent_intM2 _root_.OSR.Toolkit.lp51ElementaryTangent_intM1 _root_.OSR.Toolkit.lp51ElementaryTangent_intF _root_.OSR.Toolkit.lp51ElementaryTangent_cintZ _root_.OSR.Toolkit.lp51ElementaryTangent_cintTh _root_.OSR.Toolkit.lp51ElementaryTangent_cintT _root_.OSR.Toolkit.lp51ElementaryTangent_cintS _root_.OSR.Toolkit.lp51ElementaryTangent_cintO _root_.OSR.Toolkit.lp51ElementaryTangent_cintM6 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM4 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM3 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM2 _root_.OSR.Toolkit.lp51ElementaryTangent_cintM1 _root_.OSR.Toolkit.lp51ElementaryTangent_cintF
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem r4113c23_sine_necessary (extra:List Cond)
    (valid : AntiderivRecHolds .real "x" (Rubi.S4_1_1_3.rule23.conditions++extra)
      Rubi.S4_1_1_3.rule23.body Rubi.S4_1_1_3.rule23.result Rubi.S4_1_1_3.rule23.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ Rubi.S4_1_1_3.rule23.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) Rubi.S4_1_1_3.rule23.body) :
    Real.sin (env "e"+env "f"*t)≠0 := by
  have H := ((valid env gs t hs).1 _ (show Rubi.S4_1_1_3.rule23.integrals[0]! ∈ Rubi.S4_1_1_3.rule23.integrals by simp [Rubi.S4_1_1_3.rule23])).self_of_nhds
  norm_num [Rubi.S4_1_1_3.rule23,Defined,eval,Interp.real] at H
  tauto

theorem residual_sum (a b g s c w:ℝ) (h:a^2-b^2≠0)
    (hs:s≠0) (hc:c≠0) (hv:a+b*s≠0) (circle:s^2+c^2=1) :
    a*(a^2-b^2)⁻¹*(w*(g*(s/c))*(g*(s/c))*(s^2)⁻¹) -
    b*g*(a^2-b^2)⁻¹*(w*(g*(s/c))*c⁻¹) -
    a^2*g^2*(a^2-b^2)⁻¹*(w*(a+b*s)⁻¹)
    = w*(g*(s/c))*(g*(s/c))*(a+b*s)⁻¹ := by
  field_simp
  grobner

end

end OSR.Toolkit
