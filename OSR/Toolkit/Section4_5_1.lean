module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_5_10.Stated
public import OSR.Rubi.C4.S4_5_11.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_3.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_5_10.rule8
  _root_.OSR.Rubi.S4_5_1_2.rule50
  _root_.OSR.Rubi.S4_5_10.rule5
  _root_.OSR.Rubi.S4_5_10.rule7
  _root_.OSR.Rubi.S4_5_10.rule9_listRule9
  _root_.OSR.Rubi.S4_5_1_2.rule2
  _root_.OSR.Rubi.S4_5_1_2.rule23
  _root_.OSR.Rubi.S4_5_1_2.rule51_listRule50
  _root_.OSR.Rubi.S4_5_1_2.rule54
  _root_.OSR.Rubi.S4_5_1_4.rule3_listRule3
  _root_.OSR.Rubi.S4_5_10.rule6
  _root_.OSR.Rubi.S4_5_1_2.rule1
  _root_.OSR.Rubi.S4_5_1_2.rule53
  _root_.OSR.Rubi.S4_5_1_2.rule7
  _root_.OSR.Rubi.S4_5_11.rule17_x
  _root_.OSR.Rubi.S4_5_11.rule18
  _root_.OSR.Rubi.S4_5_1_2.rule26
  _root_.OSR.Rubi.S4_5_1_2.rule55
  _root_.OSR.Rubi.S4_5_1_2.rule56
  _root_.OSR.Rubi.S4_5_1_3.rule4
  _root_.OSR.Rubi.S4_5_1_1.rule10
  _root_.OSR.Rubi.S4_5_1_1.rule12
  _root_.OSR.Rubi.S4_5_1_1.rule17
  _root_.OSR.Rubi.S4_5_1_1.rule20
  _root_.OSR.Rubi.S4_5_1_3.rule5
  _root_.OSR.Rubi.S4_5_1_4.rule10
  _root_.OSR.Rubi.S4_5_1_2.rule36
  _root_.OSR.Rubi.S4_5_1_2.rule37
  _root_.OSR.Rubi.S4_5_1_2.rule75
  _root_.OSR.Rubi.S4_5_1_2.rule78
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_5_1_real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

theorem section4_5_1_complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

theorem section4_5_1_half_real (k : ℤ) (h : (2 : ℝ)⁻¹ = k) : False := by
  have h2 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rw [← h]; norm_num
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

theorem section4_5_1_hasDerivAt_sin {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_5_1_hasDerivAt_cos {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_5_1_real_tri : (∀ z, Interp.real.tan z = Interp.real.sin z * (Interp.real.cos z)⁻¹) ∧
    (∀ z, Interp.real.fn .sec z = (Interp.real.cos z)⁻¹) ∧
      (∀ z, Interp.real.fn .csc z = (Interp.real.sin z)⁻¹) ∧
      (∀ z, Interp.real.cos z ≠ 0 → Interp.real.fnDefined .sec z) ∧
      ∀ z, Interp.real.tanDefined z → Interp.real.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.real, div_eq_mul_inv] using Real.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.real, Fn.sec, one_div], fun z => by simp
      [Interp.real, Fn.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem section4_5_1_complex_tri :
    (∀ z, Interp.complex.tan z = Interp.complex.sin z * (Interp.complex.cos z)⁻¹) ∧
    (∀ z, Interp.complex.fn .sec z = (Interp.complex.cos z)⁻¹) ∧
      (∀ z, Interp.complex.fn .csc z = (Interp.complex.sin z)⁻¹) ∧
      (∀ z, Interp.complex.cos z ≠ 0 → Interp.complex.fnDefined .sec z) ∧
      ∀ z, Interp.complex.tanDefined z → Interp.complex.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.complex, div_eq_mul_inv] using Complex.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.complex, FnC.sec, one_div], fun z => by simp
      [Interp.complex, FnC.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem section4_5_1_hasDerivAt_tan {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.tan (a + b * v)) ((I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((section4_5_1_hasDerivAt_sin trig a b t).mul ((section4_5_1_hasDerivAt_cos trig a b t).fun_inv hc)).congr_deriv ?_
  have := trig.2.2 (a + b * t)
  field_simp
  linear_combination b * this

theorem section4_5_1_hasDerivAt_sec {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .sec z = (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .sec (a + b * v))
      (I.sin (a + b * t) * (I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((section4_5_1_hasDerivAt_cos trig a b t).fun_inv hc).congr_deriv ?_
  field_simp

theorem section4_5_1_hasDerivAt_csc {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .csc z = (I.sin z)⁻¹) (a b t : 𝕜) (hs : I.sin (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .csc (a + b * v))
      (-(I.cos (a + b * t) * (I.sin (a + b * t) ^ 2)⁻¹) * b) t := by
  simp only [h]
  refine ((section4_5_1_hasDerivAt_sin trig a b t).fun_inv hs).congr_deriv ?_
  field_simp

theorem section4_5_1_defined_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u p : 𝕜} (h : P.powDefined u p) : P.powDefined u (p + -3) := by
  simpa using K.defined_add_int (-3) h

theorem section4_5_1_pow_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) : P.pow u (p + -3) = P.pow u p * (u ^ 3)⁻¹ := by
  have := K.pow_add_int u p (-3) hu
  simp only [Int.cast_neg, Int.cast_ofNat, zpow_neg] at this
  exact_mod_cast this

theorem section4_5_1_real_tand (a b t : ℝ) (h : Interp.real.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.real.tan (a + b * v))
      ((1 + Interp.real.tan (a + b * t) ^ 2) * b) t := by
  refine (section4_5_1_hasDerivAt_tan section4_5_1_real_trig section4_5_1_real_tri.1 a b t h).congr_deriv ?_
  rw [section4_5_1_real_tri.1]
  have h1 := section4_5_1_real_trig.2.2 (a + b * t)
  have h2 : Interp.real.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

theorem section4_5_1_real_cot (z : ℝ) :
    Interp.real.fn .cot z = Interp.real.cos z * (Interp.real.sin z)⁻¹ := by
  simpa [Interp.real, div_eq_mul_inv] using Real.cot_eq_cos_div_sin z

theorem section4_5_1_real_cscd (a b t : ℝ) (h : Interp.real.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => Interp.real.fn .csc (a + b * v))
      (-(Interp.real.fn .csc (a + b * t) * Interp.real.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => Interp.real.fn .cot (a + b * v))
      (-(Interp.real.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : Interp.real.sin (a + b * t) ≠ 0 := h
  have h1 := section4_5_1_real_trig.2.2 (a + b * t)
  constructor
  · refine (section4_5_1_hasDerivAt_csc section4_5_1_real_trig section4_5_1_real_tri.2.2.1 a b t h2).congr_deriv ?_
    rw [section4_5_1_real_cot, section4_5_1_real_tri.2.2.1]
    field_simp
  · simp only [section4_5_1_real_cot]
    refine ((section4_5_1_hasDerivAt_cos section4_5_1_real_trig a b t).mul
      ((section4_5_1_hasDerivAt_sin section4_5_1_real_trig a b t).fun_inv h2)).congr_deriv ?_
    rw [section4_5_1_real_tri.2.2.1]
    field_simp
    linear_combination -b * h1

theorem section4_5_1_complex_tand (a b t : ℂ) (h : Interp.complex.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.tan (a + b * v))
      ((1 + Interp.complex.tan (a + b * t) ^ 2) * b) t := by
  refine (section4_5_1_hasDerivAt_tan section4_5_1_complex_trig section4_5_1_complex_tri.1 a b t h).congr_deriv ?_
  rw [section4_5_1_complex_tri.1]
  have h1 := section4_5_1_complex_trig.2.2 (a + b * t)
  have h2 : Interp.complex.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

theorem section4_5_1_complex_cot (z : ℂ) :
    Interp.complex.fn .cot z = Interp.complex.cos z * (Interp.complex.sin z)⁻¹ := by
  simpa [Interp.complex, div_eq_mul_inv] using Complex.cot_eq_cos_div_sin z

theorem section4_5_1_complex_cscd (a b t : ℂ) (h : Interp.complex.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.fn .csc (a + b * v))
      (-(Interp.complex.fn .csc (a + b * t) * Interp.complex.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => Interp.complex.fn .cot (a + b * v))
      (-(Interp.complex.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : Interp.complex.sin (a + b * t) ≠ 0 := h
  have h1 := section4_5_1_complex_trig.2.2 (a + b * t)
  constructor
  · refine (section4_5_1_hasDerivAt_csc section4_5_1_complex_trig section4_5_1_complex_tri.2.2.1 a b t h2).congr_deriv ?_
    rw [section4_5_1_complex_cot, section4_5_1_complex_tri.2.2.1]
    field_simp
  · simp only [section4_5_1_complex_cot]
    refine ((section4_5_1_hasDerivAt_cos section4_5_1_complex_trig a b t).mul
      ((section4_5_1_hasDerivAt_sin section4_5_1_complex_trig a b t).fun_inv h2)).congr_deriv ?_
    rw [section4_5_1_complex_tri.2.2.1]
    field_simp
    linear_combination -b * h1

end

end OSR.Toolkit
