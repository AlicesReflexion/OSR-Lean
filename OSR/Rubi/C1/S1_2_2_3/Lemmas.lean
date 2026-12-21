module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_2_3StatedQuartic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_3

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem root_sq {u v : ℝ} (hv : 0 ≤ v) (h : u = v ^ 2) : Interp.real.root u 2 = v := by
  change Real.sqrt u = v
  rw [h, Real.sqrt_sq hv]

theorem pow_four (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem pow_bounds {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 16 := by
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨by linarith, h3, h4, by nlinarith, by nlinarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow4 (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl

theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
theorem ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

theorem pos_of_root {u : ℝ} (h : √u ≠ 0) : 0 < u :=
  Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg u) h.symm)

theorem split_b {a b c x : ℝ} (hc : c < 0) (hd : 0 < b ^ 2 + -(4 * a * c))
    (h : 0 < a + b * x ^ 2 + c * x ^ 4) :
    0 < b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2 ∧
    0 < -b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2) ∧
    √(b + √(b ^ 2 + -(4 * a * c)) + 2 * c * x ^ 2) *
      √(-b + √(b ^ 2 + -(4 * a * c)) + -(2 * c * x ^ 2)) =
      2 * √(-c) * √(a + b * x ^ 2 + c * x ^ 4) := by
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have e : (b + q + 2 * c * x ^ 2) * (-b + q + -(2 * c * x ^ 2)) =
      2 ^ 2 * (-c) * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination hq2
  have hc' : 0 < -c := by linarith
  obtain ⟨h1, h2⟩ := Toolkit.section1_2_2_3StatedQuartic_both_pos (by rw [e]; positivity) (by linarith :
    0 < (b + q + 2 * c * x ^ 2) + (-b + q + -(2 * c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem split_r {a c x : ℝ} (hc : c < 0) (ha : 0 < a) (h : 0 < a + c * x ^ 4) :
    0 < √(-(a * c)) + c * x ^ 2 ∧ 0 < √(-(a * c)) + -(c * x ^ 2) ∧
    √(√(-(a * c)) + c * x ^ 2) * √(√(-(a * c)) + -(c * x ^ 2)) =
      √(-c) * √(a + c * x ^ 4) := by
  have hc' : 0 < -c := by linarith
  have hd : 0 < -(a * c) := by nlinarith
  have hq := Real.sqrt_pos.2 hd
  have hq2 := Real.sq_sqrt hd.le
  generalize √(-(a * c)) = q at *
  have e : (q + c * x ^ 2) * (q + -(c * x ^ 2)) = (-c) * (a + c * x ^ 4) := by
    linear_combination hq2
  obtain ⟨h1, h2⟩ := Toolkit.section1_2_2_3StatedQuartic_both_pos (by rw [e]; positivity) (by linarith :
    0 < (q + c * x ^ 2) + (q + -(c * x ^ 2)))
  refine ⟨h1, h2, ?_⟩
  rw [← Real.sqrt_mul h1.le, e, Real.sqrt_mul hc'.le]

end

end OSR.Rubi.S1_2_2_3
