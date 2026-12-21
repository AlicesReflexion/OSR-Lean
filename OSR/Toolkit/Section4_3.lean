module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_11.Stated
public import OSR.Rubi.C4.S4_3_1_1.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_2_3.Stated
public import OSR.Rubi.C4.S4_3_3_1.Stated
public import OSR.Rubi.C4.S4_3_4_1.Stated
public import OSR.Rubi.C4.S4_3_4_2.Stated
public import OSR.Rubi.C4.S4_3_9.Stated
public import OSR.Toolkit.Lp49ElementaryReal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_3_1_2.listRule23
  _root_.OSR.Rubi.S4_3_10.rule5_listRule5
  _root_.OSR.Rubi.S4_3_1_1.rule1_listRule1
  _root_.OSR.Rubi.S4_3_1_1.rule12
  _root_.OSR.Rubi.S4_3_1_1.rule8
  _root_.OSR.Rubi.S4_3_2_1.rule8
  _root_.OSR.Rubi.S4_3_4_1.rule13
  _root_.OSR.Rubi.S4_3_4_1.rule3
  _root_.OSR.Rubi.S4_3_4_2.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule15_listRule15
  _root_.OSR.Rubi.S4_3_4_2.rule4
  _root_.OSR.Rubi.S4_3_1_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule23
  _root_.OSR.Rubi.S4_3_2_1.rule7
  _root_.OSR.Rubi.S4_3_4_1.rule12
  _root_.OSR.Rubi.S4_3_4_1.rule4
  _root_.OSR.Rubi.S4_3_4_2.rule14
  _root_.OSR.Rubi.S4_3_9.rule1
  _root_.OSR.Rubi.S4_3_4_2.rule2
  _root_.OSR.Rubi.S4_3_9.rule16
  _root_.OSR.Rubi.S4_3_9.rule2
  _root_.OSR.Rubi.S4_3_9.rule15
  _root_.OSR.Rubi.S4_3_3_1.rule4
  _root_.OSR.Rubi.S4_3_9.rule21
  _root_.OSR.Rubi.S4_3_9.rule22
  _root_.OSR.Rubi.S4_3_4_2.rule7_listRule7
  _root_.OSR.Rubi.S4_3_11.rule23_listRule19
  _root_.OSR.Rubi.S4_3_11.rule24
  _root_.OSR.Rubi.S4_3_4_2.rule6_listRule6
  _root_.OSR.Rubi.S4_3_1_2.rule1
  _root_.OSR.Rubi.S4_3_2_1.rule24
  _root_.OSR.Rubi.S4_3_3_1.rule19_listRule18
  _root_.OSR.Rubi.S4_3_3_1.rule5
  _root_.OSR.Rubi.S4_3_4_1.rule14
  _root_.OSR.Rubi.S4_3_4_1.rule15
  _root_.OSR.Rubi.S4_3_4_2.rule3
  _root_.OSR.Rubi.S4_3_9.rule19
  _root_.OSR.Rubi.S4_3_1_2.rule23
  _root_.OSR.Rubi.S4_3_4_1.rule2
  _root_.OSR.Rubi.S4_3_4_1.rule1
  _root_.OSR.Rubi.S4_3_9.rule20
  _root_.OSR.Rubi.S4_3_2_3.rule5
  _root_.OSR.Toolkit.crossSum
  _root_.OSR.Rubi.S4_3_3_1.rule13
  _root_.OSR.Rubi.S4_3_2_1.rule46
  _root_.OSR.Rubi.S4_3_2_1.rule49
  _root_.OSR.Rubi.S4_3_2_1.rule51
  _root_.OSR.Rubi.S4_3_3_1.rule18
  _root_.OSR.Rubi.S4_3_4_2.rule5
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_3_real_trig : (∀ z, HasDerivAt Interp.real.sin (Interp.real.cos z) z) ∧
    (∀ z, HasDerivAt Interp.real.cos (-Interp.real.sin z) z) ∧
      ∀ z, Interp.real.sin z ^ 2 + Interp.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

theorem section4_3_complex_trig : (∀ z, HasDerivAt Interp.complex.sin (Interp.complex.cos z) z) ∧
    (∀ z, HasDerivAt Interp.complex.cos (-Interp.complex.sin z) z) ∧
      ∀ z, Interp.complex.sin z ^ 2 + Interp.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

theorem section4_3_hasDerivAt_sin {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_3_hasDerivAt_cos {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem section4_3_real_tri : (∀ z, Interp.real.tan z = Interp.real.sin z * (Interp.real.cos z)⁻¹) ∧
    (∀ z, Interp.real.fn .sec z = (Interp.real.cos z)⁻¹) ∧
      (∀ z, Interp.real.fn .csc z = (Interp.real.sin z)⁻¹) ∧
      (∀ z, Interp.real.cos z ≠ 0 → Interp.real.fnDefined .sec z) ∧
      ∀ z, Interp.real.tanDefined z → Interp.real.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.real, div_eq_mul_inv] using Real.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.real, Fn.sec, one_div], fun z => by simp
      [Interp.real, Fn.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem section4_3_complex_tri :
    (∀ z, Interp.complex.tan z = Interp.complex.sin z * (Interp.complex.cos z)⁻¹) ∧
    (∀ z, Interp.complex.fn .sec z = (Interp.complex.cos z)⁻¹) ∧
      (∀ z, Interp.complex.fn .csc z = (Interp.complex.sin z)⁻¹) ∧
      (∀ z, Interp.complex.cos z ≠ 0 → Interp.complex.fnDefined .sec z) ∧
      ∀ z, Interp.complex.tanDefined z → Interp.complex.cos z ≠ 0 :=
  ⟨fun z => by simpa [Interp.complex, div_eq_mul_inv] using Complex.tan_eq_sin_div_cos z,
    fun z => by simp [Interp.complex, FnC.sec, one_div], fun z => by simp
      [Interp.complex, FnC.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem section4_3_hasDerivAt_tan {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.tan (a + b * v)) ((I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((section4_3_hasDerivAt_sin trig a b t).mul ((section4_3_hasDerivAt_cos trig a b t).fun_inv hc)).congr_deriv ?_
  have := trig.2.2 (a + b * t)
  field_simp
  linear_combination b * this

theorem section4_3_hasDerivAt_sec {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .sec z = (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .sec (a + b * v))
      (I.sin (a + b * t) * (I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((section4_3_hasDerivAt_cos trig a b t).fun_inv hc).congr_deriv ?_
  field_simp

theorem section4_3_hasDerivAt_csc {I : Interp 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .csc z = (I.sin z)⁻¹) (a b t : 𝕜) (hs : I.sin (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .csc (a + b * v))
      (-(I.cos (a + b * t) * (I.sin (a + b * t) ^ 2)⁻¹) * b) t := by
  simp only [h]
  refine ((section4_3_hasDerivAt_sin trig a b t).fun_inv hs).congr_deriv ?_
  field_simp

theorem section4_3_defined_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u p : 𝕜} (h : P.powDefined u p) : P.powDefined u (p + -3) := by
  simpa using K.defined_add_int (-3) h

theorem section4_3_pow_add_neg_three {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) : P.pow u (p + -3) = P.pow u p * (u ^ 3)⁻¹ := by
  have := K.pow_add_int u p (-3) hu
  simp only [Int.cast_neg, Int.cast_ofNat, zpow_neg] at this
  exact_mod_cast this

theorem section4_3_iv (z : ℂ) (k : ℤ) (h : z = k) : ∃ n, intValue? z = some n :=
  ⟨k, (intValue?_eq _ _).2 h⟩

theorem section4_3_real_tand (a b t : ℝ) (h : Interp.real.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.real.tan (a + b * v))
      ((1 + Interp.real.tan (a + b * t) ^ 2) * b) t := by
  refine (section4_3_hasDerivAt_tan section4_3_real_trig section4_3_real_tri.1 a b t h).congr_deriv ?_
  rw [section4_3_real_tri.1]
  have h1 := section4_3_real_trig.2.2 (a + b * t)
  have h2 : Interp.real.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

theorem section4_3_real_cot (z : ℝ) :
    Interp.real.fn .cot z = Interp.real.cos z * (Interp.real.sin z)⁻¹ := by
  simpa [Interp.real, div_eq_mul_inv] using Real.cot_eq_cos_div_sin z

theorem real_cscr (z : ℝ) (h : Interp.real.fnDefined .csc z) :
    Interp.real.fn .csc z ^ 2 = 1 + Interp.real.fn .cot z ^ 2 := by
  rw [section4_3_real_cot, section4_3_real_tri.2.2.1]
  have h1 := section4_3_real_trig.2.2 z
  have h2 : Interp.real.sin z ≠ 0 := h
  field_simp
  linear_combination -h1

theorem section4_3_real_cscd (a b t : ℝ) (h : Interp.real.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => Interp.real.fn .csc (a + b * v))
      (-(Interp.real.fn .csc (a + b * t) * Interp.real.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => Interp.real.fn .cot (a + b * v))
      (-(Interp.real.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : Interp.real.sin (a + b * t) ≠ 0 := h
  have h1 := section4_3_real_trig.2.2 (a + b * t)
  constructor
  · refine (section4_3_hasDerivAt_csc section4_3_real_trig section4_3_real_tri.2.2.1 a b t h2).congr_deriv ?_
    rw [section4_3_real_cot, section4_3_real_tri.2.2.1]
    field_simp
  · simp only [section4_3_real_cot]
    refine ((section4_3_hasDerivAt_cos section4_3_real_trig a b t).mul
      ((section4_3_hasDerivAt_sin section4_3_real_trig a b t).fun_inv h2)).congr_deriv ?_
    rw [section4_3_real_tri.2.2.1]
    field_simp
    linear_combination -b * h1

theorem section4_3_complex_tand (a b t : ℂ) (h : Interp.complex.tanDefined (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.tan (a + b * v))
      ((1 + Interp.complex.tan (a + b * t) ^ 2) * b) t := by
  refine (section4_3_hasDerivAt_tan section4_3_complex_trig section4_3_complex_tri.1 a b t h).congr_deriv ?_
  rw [section4_3_complex_tri.1]
  have h1 := section4_3_complex_trig.2.2 (a + b * t)
  have h2 : Interp.complex.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

theorem section4_3_complex_cot (z : ℂ) :
    Interp.complex.fn .cot z = Interp.complex.cos z * (Interp.complex.sin z)⁻¹ := by
  simpa [Interp.complex, div_eq_mul_inv] using Complex.cot_eq_cos_div_sin z

theorem complex_cscr (z : ℂ) (h : Interp.complex.fnDefined .csc z) :
    Interp.complex.fn .csc z ^ 2 = 1 + Interp.complex.fn .cot z ^ 2 := by
  rw [section4_3_complex_cot, section4_3_complex_tri.2.2.1]
  have h1 := section4_3_complex_trig.2.2 z
  have h2 : Interp.complex.sin z ≠ 0 := h
  field_simp
  linear_combination -h1

theorem section4_3_complex_cscd (a b t : ℂ) (h : Interp.complex.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.fn .csc (a + b * v))
      (-(Interp.complex.fn .csc (a + b * t) * Interp.complex.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => Interp.complex.fn .cot (a + b * v))
      (-(Interp.complex.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : Interp.complex.sin (a + b * t) ≠ 0 := h
  have h1 := section4_3_complex_trig.2.2 (a + b * t)
  constructor
  · refine (section4_3_hasDerivAt_csc section4_3_complex_trig section4_3_complex_tri.2.2.1 a b t h2).congr_deriv ?_
    rw [section4_3_complex_cot, section4_3_complex_tri.2.2.1]
    field_simp
  · simp only [section4_3_complex_cot]
    refine ((section4_3_hasDerivAt_cos section4_3_complex_trig a b t).mul
      ((section4_3_hasDerivAt_sin section4_3_complex_trig a b t).fun_inv h2)).congr_deriv ?_
    rw [section4_3_complex_tri.2.2.1]
    field_simp
    linear_combination -b * h1

end

end OSR.Toolkit
