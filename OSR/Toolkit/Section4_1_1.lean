module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_0_3.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_2.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_0_1.rule2
  _root_.OSR.Rubi.S4_1_1_3.rule1_listRule1
  _root_.OSR.Rubi.S4_1_1_2.rule33
  _root_.OSR.Rubi.S4_1_0_2.rule17
  _root_.OSR.Rubi.S4_1_1_2.rule3_x
  _root_.OSR.Rubi.S4_1_1_2.rule25
  _root_.OSR.Rubi.S4_1_1_2.rule26
  _root_.OSR.Rubi.S4_1_1_3.rule24
  _root_.OSR.Rubi.S4_1_0_1.rule10
  _root_.OSR.Rubi.S4_1_0_1.rule7
  _root_.OSR.Rubi.S4_1_0_1.rule8
  _root_.OSR.Rubi.S4_1_0_1.rule9
  _root_.OSR.Rubi.S4_1_1_1.rule19
  _root_.OSR.Rubi.S4_1_1_1.rule26
  _root_.OSR.Rubi.S4_1_1_1.rule3
  _root_.OSR.Rubi.S4_1_1_1.rule4
  _root_.OSR.Rubi.S4_1_0_2.rule11
  _root_.OSR.Rubi.S4_1_0_2.rule20
  _root_.OSR.Rubi.S4_1_0_2.rule21
  _root_.OSR.Rubi.S4_1_0_2.rule22
  _root_.OSR.Rubi.S4_1_0_2.rule23
  _root_.OSR.Rubi.S4_1_0_2.rule24
  _root_.OSR.Rubi.S4_1_0_2.rule25
  _root_.OSR.Rubi.S4_1_1_1.rule34
  _root_.OSR.Rubi.S4_1_0_3.rule10
  _root_.OSR.Rubi.S4_1_0_3.rule7
  _root_.OSR.Rubi.S4_1_0_3.rule8
  _root_.OSR.Rubi.S4_1_0_3.rule9
  _root_.OSR.Rubi.S4_1_0_1.rule5
  _root_.OSR.Rubi.S4_1_0_1.rule6
  _root_.OSR.Rubi.S4_1_0_3.rule14
  _root_.OSR.Rubi.S4_1_1_3.rule23
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_1_1_half_real (k : ℤ) (h : (2 : ℝ)⁻¹ = k) : False := by
  have h2 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rw [← h]; norm_num
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

theorem section4_1_1_hasDerivAt_sin {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_1_1_hasDerivAt_cos {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_1_1_hasDerivAt_tan {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.tan (a + b * v)) ((I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((section4_1_1_hasDerivAt_sin trig a b t).mul ((section4_1_1_hasDerivAt_cos trig a b t).fun_inv hc)).congr_deriv ?_
  have := trig.2.2 (a + b * t)
  field_simp
  linear_combination b * this

theorem section4_1_1_hasDerivAt_sec {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .sec z = (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .sec (a + b * v))
      (I.sin (a + b * t) * (I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((section4_1_1_hasDerivAt_cos trig a b t).fun_inv hc).congr_deriv ?_
  field_simp

theorem section4_1_1_hasDerivAt_csc {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .csc z = (I.sin z)⁻¹) (a b t : 𝕜) (hs : I.sin (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .csc (a + b * v))
      (-(I.cos (a + b * t) * (I.sin (a + b * t) ^ 2)⁻¹) * b) t := by
  simp only [h]
  refine ((section4_1_1_hasDerivAt_sin trig a b t).fun_inv hs).congr_deriv ?_
  field_simp

end

end OSR.Toolkit
