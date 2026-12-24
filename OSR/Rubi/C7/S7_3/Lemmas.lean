module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Section 7.3: derivatives of `artanh`, `artanh` as a logarithm, and `exp(n artanh(a x))` -/

namespace OSR.Rubi.S7_3

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

theorem atanhRel : Toolkit.Rel I E (Toolkit.Statements.lp40HyperRules_atanh Toolkit.leftArg) (Toolkit.Statements.lp40HyperRules_atanh Toolkit.rightArg) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := Toolkit.inverseRel I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg (I.fn .arctanh) eq⟩

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- `artanh (c x)` has derivative `c / (1 - c^2 x^2)` on `|c x| < 1`. -/
theorem hasDerivAt_artanh_mul {c t : ℝ} (h1 : -1 < c * t) (h2 : c * t < 1) :
    HasDerivAt (fun w => Real.artanh (c * w)) (c * (1 - c ^ 2 * t ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    ((hasDerivAt_id' t).const_mul c)
  refine h.congr_deriv ?_
  rw [mul_pow]; ring

/-- `artanh (1/(c x))` has derivative `c / (1 - c^2 x^2)` on `|c x| > 1`. -/
theorem hasDerivAt_artanh_inv {c t : ℝ} (hct : c * t ≠ 0) (h1 : -1 < (c * t)⁻¹)
    (h2 : (c * t)⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c * w)⁻¹) (c * (1 - c ^ 2 * t ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    (((hasDerivAt_id' t).const_mul c).inv hct)
  refine h.congr_deriv ?_
  have hy2 : ((c * t)⁻¹) ^ 2 < 1 := by nlinarith
  have hm : (c * t) ^ 2 * ((c * t)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
  have hgt : 1 < (c * t) ^ 2 := by nlinarith [sq_nonneg ((c * t)⁻¹)]
  have hD2 : 1 - (c * t) ^ 2 ≠ 0 := by linarith
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hct
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hct
  have hD2' : 1 - c ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD2
  have h3 : 1 - ((c * t)⁻¹) ^ 2 = -(1 - (c * t) ^ 2) / (c * t) ^ 2 := by
    field_simp
    ring
  rw [h3, ← mul_pow]
  field_simp

/-- On `|c x| < 1` or `|c x| > 1`, `1 - c^2 x^2 ≠ 0`. -/
theorem one_sub_sq_mul_ne {c t : ℝ} (h1 : -1 < c * t) (h2 : c * t < 1) :
    1 - c ^ 2 * t ^ 2 ≠ 0 := by
  rw [← mul_pow]; exact (sub_pos.mpr (by nlinarith)).ne'

theorem one_sub_sq_inv_ne {c t : ℝ} (hct : c * t ≠ 0) (h1 : -1 < (c * t)⁻¹)
    (h2 : (c * t)⁻¹ < 1) : 1 - c ^ 2 * t ^ 2 ≠ 0 := by
  have hy2 : ((c * t)⁻¹) ^ 2 < 1 := by nlinarith
  have hm : (c * t) ^ 2 * ((c * t)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
  have hgt : 1 < (c * t) ^ 2 := by nlinarith [sq_nonneg ((c * t)⁻¹)]
  rw [← mul_pow]; linarith

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem ln_r (u : ℝ) : Interp.real.ln u = Real.log u := rfl

theorem lnD_r (u : ℝ) : Interp.real.lnDefined u ↔ 0 < u := Iff.rfl

theorem artanh_log {u : ℝ} (h : -1 < u ∧ u < 1) :
    Real.artanh u = 2⁻¹ * Real.log (1 + u) + -(2⁻¹ * Real.log (1 + -u)) := by
  have h1 : 0 < 1 + u := by linarith [h.1]
  have h2 : 0 < 1 + -u := by linarith [h.2]
  rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
    Real.log_div h1.ne' h2.ne']
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `exp (n artanh u)` as a product of powers of `1 + u` and `1 - u`. -/
theorem exp_artanh {u : ℝ} (n : ℝ) (h1 : 0 < 1 + u) (h2 : 0 < 1 + -u) :
    Real.exp (n * Real.artanh u) = (1 + u) ^ (n * 2⁻¹) * ((1 + -u) ^ (n * 2⁻¹))⁻¹ := by
  have e : Real.artanh u = (Real.log (1 + u) - Real.log (1 + -u)) * 2⁻¹ := by
    rw [Real.artanh, Real.log_sqrt (by rw [sub_eq_add_neg]; positivity), sub_eq_add_neg,
      Real.log_div h1.ne' h2.ne']
    ring
  rw [e, Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

theorem pos_of {u : ℝ} (h : -1 < u ∧ u < 1) : 0 < 1 + u ∧ 0 < 1 + -u :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

theorem sq_fac (a x : ℝ) : 1 + -(a ^ 2 * x ^ 2) = (1 + a * x) * (1 + -(a * x)) := by ring

theorem ne_of_inv {a x : ℝ} (h : ¬a = 0 ∧ ¬x = 0 ∨
    (0 < a * x ∨ a * x ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : a * x ≠ 0 :=
  h.elim (fun h => mul_ne_zero h.1 h.2) fun h => h.elim (fun h => h.ne') fun h => h.1

theorem exp_inv_d {a t : ℝ} (n : ℝ) (h0 : a * t ≠ 0)
    (h : -1 < (a * t)⁻¹ ∧ (a * t)⁻¹ < 1) :
    HasDerivAt (fun v => Real.exp (n * Real.artanh (a * v)⁻¹))
      (Real.exp (n * Real.artanh (a * t)⁻¹) * (-(n * a) * ((a * t) ^ 2 - 1)⁻¹)) t := by
  have hi : HasDerivAt (fun v => (a * v)⁻¹) (-a / (a * t) ^ 2) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).fun_inv h0
  have hb := InvCalc.real.arctanh _ h
  have hd := ((hb.comp t hi).const_mul n).exp
  refine hd.congr_deriv ?_
  have h2 := (Toolkit.inv_sq h0 h).ne'
  have h3 := InvCalc.real.arctanh_ne _ h
  change Real.exp (n * Real.artanh (a * t)⁻¹) * _ = _
  generalize Real.artanh (a * t)⁻¹ = X
  congr 1
  generalize a * t = w at *
  have e : 1 - w⁻¹ ^ 2 = (w ^ 2 - 1) * (w ^ 2)⁻¹ := by field_simp
  rw [e]
  field_simp

theorem not_int {n : ℝ} (h : ∀ x : ℤ, ¬Interp.real.toInt? n = some x) (k : ℤ) : n ≠ k :=
  fun e => h k ((Interp.real.toInt?_eq _ _).2 e)

end

end OSR.Rubi.S7_3
