module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow4 (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
theorem ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

theorem shift_r {u p : ℝ} (k : ℤ) (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p + k = j :=
  h.imp_right fun ⟨h0, j, hj⟩ => ⟨h0, j + k, by rw [hj]; push_cast; ring⟩

/-- A quartic `a + b x² + c x⁴` with negative discriminant is a product of two quadratics. -/
theorem quartic {a b c : ℝ} (hd : b ^ 2 + -(4 * a * c) < 0) :
    c ≠ 0 ∧ 0 ≤ a * c⁻¹ ∧ 0 < 2 * √(a * c⁻¹) + -(b * c⁻¹) ∧ ∀ x : ℝ,
      a + b * x ^ 2 + c * x ^ 4 =
      c * ((√(a * c⁻¹) + -(√(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x) + x ^ 2) *
        (√(a * c⁻¹) + √(2 * √(a * c⁻¹) + -(b * c⁻¹)) * x + x ^ 2)) := by
  have hac : 0 < a * c := by nlinarith [sq_nonneg b]
  have c0 : c ≠ 0 := right_ne_zero_of_mul hac.ne'
  have hq : 0 ≤ a * c⁻¹ := by
    have e : a * c⁻¹ = a * c * (c⁻¹) ^ 2 := by field_simp
    rw [e]
    positivity
  have q2 := Real.sq_sqrt hq
  have qn := Real.sqrt_nonneg (a * c⁻¹)
  have hb : (b * c⁻¹) ^ 2 < 4 * (a * c⁻¹) := by
    have hc : 0 < (c⁻¹) ^ 2 := by positivity
    have e : (b * c⁻¹) ^ 2 - 4 * (a * c⁻¹) = (b ^ 2 + -(4 * a * c)) * (c⁻¹) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_neg_of_neg_of_pos hd hc]
  have hr : 0 < 2 * √(a * c⁻¹) + -(b * c⁻¹) := by
    by_contra h
    nlinarith
  refine ⟨c0, hq, hr, fun x => ?_⟩
  have r2 := Real.sq_sqrt hr.le
  have i0 := mul_inv_cancel₀ c0
  generalize √(2 * √(a * c⁻¹) + -(b * c⁻¹)) = r at *
  generalize √(a * c⁻¹) = q at *
  linear_combination (c * x ^ 2) * r2 - c * q2 - (a + b * x ^ 2) * i0

end

end OSR.Rubi.S1_2_2_2
