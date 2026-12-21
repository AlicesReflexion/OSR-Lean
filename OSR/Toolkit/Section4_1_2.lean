module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_2_1.rule15
  _root_.OSR.Rubi.S4_1_2_1.rule50
  _root_.OSR.Rubi.S4_1_2_2.rule47
  _root_.OSR.Rubi.S4_1_2_2.rule86
  _root_.OSR.Rubi.S4_1_2_1.rule27
  _root_.OSR.Rubi.S4_1_2_2.rule28
  _root_.OSR.Rubi.S4_1_2_2.rule35
  _root_.OSR.Rubi.S4_1_2_2.rule38
  _root_.OSR.Rubi.S4_1_2_2.rule46
  _root_.OSR.Rubi.S4_1_2_2.rule48
  _root_.OSR.Rubi.S4_1_2_2.rule6
  _root_.OSR.Rubi.S4_1_2_1.rule16
  _root_.OSR.Rubi.S4_1_2_1.rule17
  _root_.OSR.Rubi.S4_1_2_1.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule25_listRule25
  _root_.OSR.Rubi.S4_1_2_1.rule56
  _root_.OSR.Rubi.S4_1_2_1.rule57_listRule57
  _root_.OSR.Rubi.S4_1_2_1.rule92_listRule89
  _root_.OSR.Rubi.S4_1_2_1.rule9
  _root_.OSR.Rubi.S4_1_2_1.rule93_listRule90
  _root_.OSR.Rubi.S4_1_2_2.rule25
  _root_.OSR.Rubi.S4_1_2_2.rule33
  _root_.OSR.Rubi.S4_1_2_2.rule34
  _root_.OSR.Rubi.S4_1_2_2.rule39_listRule39
  _root_.OSR.Rubi.S4_1_2_2.rule81
  _root_.OSR.Rubi.S4_1_2_2.rule16
  _root_.OSR.Rubi.S4_1_2_2.rule23
  _root_.OSR.Rubi.S4_1_2_1.rule28
  _root_.OSR.Rubi.S4_1_2_1.rule58
  _root_.OSR.Rubi.S4_1_2_2.rule26_listRule26
  _root_.OSR.Rubi.S4_1_2_2.rule45_listRule45
  _root_.OSR.Rubi.S4_1_2_1.rule18
  _root_.OSR.Rubi.S4_1_2_1.rule26
  _root_.OSR.Rubi.S4_1_2_1.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule30
  _root_.OSR.Rubi.S4_1_2_1.rule60
  _root_.OSR.Rubi.S4_1_2_2.rule1
  _root_.OSR.Rubi.S4_1_2_2.rule69
  _root_.OSR.Rubi.S4_1_2_2.rule70
  _root_.OSR.Rubi.S4_1_2_2.rule79
  _root_.OSR.Rubi.S4_1_2_2.rule80
  _root_.OSR.Rubi.S4_1_2_2.rule68
  _root_.OSR.Rubi.S4_1_2_3.rule29
  _root_.OSR.Rubi.S4_1_2_1.rule45
  _root_.OSR.Rubi.S4_1_2_1.rule46
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_1_2_hasDerivAt_sin {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_1_2_hasDerivAt_cos {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_1_2_defined_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u p : 𝕜} (h : P.powDefined u p) : P.powDefined u (p + -3) := by
  simpa using K.defined_add_int (-3) h

theorem section4_1_2_pow_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) : P.pow u (p + -3) = P.pow u p * (u ^ 3)⁻¹ := by
  have := K.pow_add_int u p (-3) hu
  simp only [Int.cast_neg, Int.cast_ofNat, zpow_neg] at this
  exact_mod_cast this

end

end OSR.Toolkit
