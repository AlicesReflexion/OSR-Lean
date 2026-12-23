module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Section 4.3: integer exponents, and squares of tangent and cotangent -/

namespace OSR.Rubi.S4_3

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Toolkit.crossSum
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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
attribute [local simp]
  _root_.OSR.Toolkit.crossSum
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_cotd2 (a b t : ℝ) (h : Interp.real.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => Interp.real.fn .cot (a + b * v))
      (-(1 + Interp.real.fn .cot (a + b * t) ^ 2) * b) t :=
  (Toolkit.hasDerivAt_real_csc_linear a b t h).2.congr_deriv (by rw [Toolkit.real_csc_sq _ h])

theorem real_one_tan (z : ℝ) (h : Interp.real.tanDefined z) :
    1 + Interp.real.tan z ^ 2 ≠ 0 ∧ Interp.real.fn .sec z ^ 2 = 1 + Interp.real.tan z ^ 2 := by
  have h1 := Toolkit.real_trig_derivatives.2.2 z
  have h2 : Interp.real.cos z ≠ 0 := h
  have h3 : Interp.real.fn .sec z ^ 2 = 1 + Interp.real.tan z ^ 2 := by
    rw [Toolkit.real_trig_quotients.1, Toolkit.real_trig_quotients.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.real_trig_quotients.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

theorem complex_cotd2 (a b t : ℂ) (h : Interp.complex.fnDefined .cot (a + b * t)) :
    HasDerivAt (fun v => Interp.complex.fn .cot (a + b * v))
      (-(1 + Interp.complex.fn .cot (a + b * t) ^ 2) * b) t :=
  (Toolkit.hasDerivAt_complex_csc_linear a b t h).2.congr_deriv (by rw [Toolkit.complex_csc_sq _ h])

theorem complex_one_tan (z : ℂ) (h : Interp.complex.tanDefined z) :
    1 + Interp.complex.tan z ^ 2 ≠ 0 ∧ Interp.complex.fn .sec z ^ 2 = 1 + Interp.complex.tan z ^ 2 := by
  have h1 := Toolkit.complex_trig_derivatives.2.2 z
  have h2 : Interp.complex.cos z ≠ 0 := h
  have h3 : Interp.complex.fn .sec z ^ 2 = 1 + Interp.complex.tan z ^ 2 := by
    rw [Toolkit.complex_trig_quotients.1, Toolkit.complex_trig_quotients.2.1]
    field_simp
    linear_combination -h1
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.complex_trig_quotients.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h2)

end

end OSR.Rubi.S4_3
