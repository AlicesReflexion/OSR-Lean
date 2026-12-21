module

public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: lemmas (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_2_4

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl

theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem atd_r (u : ℝ) : Interp.real.fn .arccosh u = Real.arcosh u := rfl

theorem lt_r (u : ℝ) : Interp.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl

theorem root_r (u : ℝ) : Interp.real.root u 2 = Real.sqrt u := rfl

theorem rootDef_r (u : ℝ) : Interp.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [Interp.real, intValue?_eq]

theorem one_lt_of_ev {c t : ℝ} (h : ∀ᶠ w in 𝓝 t, 1 ≤ c * w) : 1 < c * t := by
  by_contra hn
  have hn := not_lt.1 hn
  have hc : c ≠ 0 := by
    intro h0
    have := h.self_of_nhds
    rw [h0, zero_mul] at this
    linarith
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h1 := hb (y := t + ε / 2) (by
      rw [Real.dist_eq, show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    nlinarith
  · have h1 := hb (y := t - ε / 2) (by
      rw [Real.dist_eq, show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    nlinarith

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem arcosh_d {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

theorem lsplit {d c p x s : ℝ} (hx : 0 < s + c * x) (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d * (s + c * x)) ^ p = d ^ p * (s + c * x) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow h.le hx.le]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem half_pow' {u p : ℝ} (hu : 0 < u) : u ^ (p + 2⁻¹) = u ^ p * √u := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow]
  norm_num

end

end OSR.Rubi.S7_2_4
