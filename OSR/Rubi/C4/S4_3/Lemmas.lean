module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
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
public import OSR.Toolkit.IntegrationRec262
public import OSR.Toolkit.IntegrationRec275
public import OSR.Toolkit.IntegrationRec276
public import OSR.Toolkit.Lp49ElementaryReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section4_3

@[expose] public section
noncomputable section

/-! # Rubi section 4.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec262_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec262_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec262_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec262_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec262_hasDerivAt_quad {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b c t : 𝕜) :
    HasDerivAt (fun w => a + b * w + c * w ^ 2) (b + 2 * c * t) t := by
  have := (Toolkit.integrationRec262_hasDerivAt_lin a b t).add ((hasDerivAt_pow 2 t).const_mul c)
  convert this using 1
  push_cast
  ring

theorem integrationRec262_tan_deriv_R (e f t : ℝ) (h : Real.cos (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Real.tan (e + f * w)) ((1 + Real.tan (e + f * t) ^ 2) * f) t := by
  refine ((Real.hasDerivAt_tan h).comp t (Toolkit.integrationRec262_hasDerivAt_lin e f t)).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  first
  | linear_combination f * Real.sin_sq_add_cos_sq (e + f * t)
  | linear_combination (-f) * Real.sin_sq_add_cos_sq (e + f * t)

theorem integrationRec262_tan_deriv_C (e f t : ℂ) (h : Complex.cos (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Complex.tan (e + f * w)) ((1 + Complex.tan (e + f * t) ^ 2) * f) t := by
  refine ((Complex.hasDerivAt_tan h).comp t (Toolkit.integrationRec262_hasDerivAt_lin e f t)).congr_deriv ?_
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  first
  | linear_combination f * Complex.sin_sq_add_cos_sq (e + f * t)
  | linear_combination (-f) * Complex.sin_sq_add_cos_sq (e + f * t)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec275_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec275_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec275_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec275_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec275_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

theorem integrationRec275_tan_deriv_R (e f t : ℝ) (h : Real.cos (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Real.tan (e + f * w)) ((1 + Real.tan (e + f * t) ^ 2) * f) t := by
  refine ((Real.hasDerivAt_tan h).comp t (Toolkit.integrationRec275_hasDerivAt_lin e f t)).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  first
  | linear_combination f * Real.sin_sq_add_cos_sq (e + f * t)
  | linear_combination (-f) * Real.sin_sq_add_cos_sq (e + f * t)

theorem integrationRec275_tan_deriv_C (e f t : ℂ) (h : Complex.cos (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Complex.tan (e + f * w)) ((1 + Complex.tan (e + f * t) ^ 2) * f) t := by
  refine ((Complex.hasDerivAt_tan h).comp t (Toolkit.integrationRec275_hasDerivAt_lin e f t)).congr_deriv ?_
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  first
  | linear_combination f * Complex.sin_sq_add_cos_sq (e + f * t)
  | linear_combination (-f) * Complex.sin_sq_add_cos_sq (e + f * t)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec276_ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec276_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec276_iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec276_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec276_hasDerivAt_quad {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b c t : 𝕜) :
    HasDerivAt (fun w => a + b * w + c * w ^ 2) (b + 2 * c * t) t := by
  have := (Toolkit.integrationRec276_hasDerivAt_lin a b t).add ((hasDerivAt_pow 2 t).const_mul c)
  convert this using 1
  push_cast
  ring

theorem integrationRec276_zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

theorem integrationRec276_tan_deriv_R (e f t : ℝ) (h : Real.cos (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Real.tan (e + f * w)) ((1 + Real.tan (e + f * t) ^ 2) * f) t := by
  refine ((Real.hasDerivAt_tan h).comp t (Toolkit.integrationRec276_hasDerivAt_lin e f t)).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  first
  | linear_combination f * Real.sin_sq_add_cos_sq (e + f * t)
  | linear_combination (-f) * Real.sin_sq_add_cos_sq (e + f * t)

theorem integrationRec276_tan_deriv_C (e f t : ℂ) (h : Complex.cos (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Complex.tan (e + f * w)) ((1 + Complex.tan (e + f * t) ^ 2) * f) t := by
  refine ((Complex.hasDerivAt_tan h).comp t (Toolkit.integrationRec276_hasDerivAt_lin e f t)).congr_deriv ?_
  rw [Complex.tan_eq_sin_div_cos]
  field_simp
  first
  | linear_combination f * Complex.sin_sq_add_cos_sq (e + f * t)
  | linear_combination (-f) * Complex.sin_sq_add_cos_sq (e + f * t)

end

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

theorem real_ord :
    (∀ a, Interp.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.real] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> linarith

theorem complex_ord :
    (∀ a, Interp.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, Interp.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [Interp.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

theorem iv_2 : ∃ n, intValue? (2 : ℂ) = some n := Toolkit.section4_3_iv _ 2 (by norm_num)

theorem iv_neg : ¬∃ n, intValue? (-1 : ℂ) = some n ∧ 0 ≤ n := by
  rintro ⟨n, hn, h0⟩
  have h1 := (intValue?_eq _ _).1 hn
  have h2 : n = -1 := by exact_mod_cast h1.symm
  omega

theorem real_sq (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

end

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
variable [CharZero 𝕜]

theorem real_cotd2 (a b t : ℝ) (h : Interp.real.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => Interp.real.fn .cot (a + b * v))
      (-(1 + Interp.real.fn .cot (a + b * t) ^ 2) * b) t :=
  (Toolkit.section4_3_real_cscd a b t h).2.congr_deriv (by rw [Toolkit.real_cscr _ h])

theorem real_one_tan (z : ℝ) (h : Interp.real.tanDefined z) :
    1 + Interp.real.tan z ^ 2 ≠ 0 ∧ Interp.real.fn .sec z ^ 2 = 1 + Interp.real.tan z ^ 2 := by
  have h1 := Toolkit.section4_3_real_trig.2.2 z
  have h2 : Interp.real.cos z ≠ 0 := h
  have h3 : Interp.real.fn .sec z ^ 2 = 1 + Interp.real.tan z ^ 2 := by
    rw [Toolkit.section4_3_real_tri.1, Toolkit.section4_3_real_tri.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.section4_3_real_tri.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

theorem complex_cotd2 (a b t : ℂ) (h : Interp.complex.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.fn .cot (a + b * v))
      (-(1 + Interp.complex.fn .cot (a + b * t) ^ 2) * b) t :=
  (Toolkit.section4_3_complex_cscd a b t h).2.congr_deriv (by rw [Toolkit.complex_cscr _ h])

theorem complex_one_tan (z : ℂ) (h : Interp.complex.tanDefined z) :
    1 + Interp.complex.tan z ^ 2 ≠ 0 ∧ Interp.complex.fn .sec z ^ 2 = 1 + Interp.complex.tan z ^ 2 := by
  have h1 := Toolkit.section4_3_complex_trig.2.2 z
  have h2 : Interp.complex.cos z ≠ 0 := h
  have h3 : Interp.complex.fn .sec z ^ 2 = 1 + Interp.complex.tan z ^ 2 := by
    rw [Toolkit.section4_3_complex_tri.1, Toolkit.section4_3_complex_tri.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.section4_3_complex_tri.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

end

end OSR.Rubi.S4_3
