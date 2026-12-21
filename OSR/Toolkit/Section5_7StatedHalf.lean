module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow4 (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem section5_7StatedHalf_def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem section5_7StatedHalf_lt_r (u v : ℝ) : Interp.real.lt u v ↔ u < v := Iff.rfl

theorem section5_7StatedHalf_root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem section5_7StatedHalf_rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

/-- A nonzero base of the power `-1`. -/
theorem section5_7StatedHalf_ne_of {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

/-- A power with a half-integer exponent has a positive base. -/
theorem pos_of_half {u p : ℝ} (hp : ∃ k : ℤ, Interp.real.toInt? (p + 2⁻¹) = some k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : 0 < u := by
  rcases h with h | ⟨-, k, hk⟩
  · exact h
  · obtain ⟨j, hj⟩ := hp
    have hj := (Interp.real.toInt?_eq _ _).1 hj
    rw [hk] at hj
    have h1 : 2 * k + 1 = 2 * j := by
      have h2 : (2 * k + 1 : ℝ) = 2 * j := by
        have hj' : (k : ℝ) + 2⁻¹ = j := hj
        linarith
      exact_mod_cast h2
    omega

theorem half_up {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExt.real.pow u (p + 2⁻¹) = PowerExt.real.pow u p * √u := by
  change u ^ (p + 2⁻¹) = u ^ p * √u
  rw [Real.rpow_add h, Real.sqrt_eq_rpow, one_div]

theorem half_down {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExt.real.pow u p = √u * PowerExt.real.pow u (p + -2⁻¹) := by
  have e := half_up (p + -2⁻¹) h
  rw [neg_add_cancel_right] at e
  rw [e, mul_comm]

end

end OSR.Toolkit
