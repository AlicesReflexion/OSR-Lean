module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Stated.Section1_1_3_2

@[expose] public section

/-! # RUBI 1.1.3.2: counterexamples at `x = 0`, mechanically stated rules

Counterexamples over `ℝ` under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`: at `x =
  0`
the integrand is defined nearby, and an integral in the result is not. -/

namespace OSR.Rubi.Section1StatedCounterexamplesI

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem pow_r (u p : ℝ) : PowerExt.real.pow u p = u ^ p := rfl
private theorem def_r (u p : ℝ) :
    PowerExt.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl
private theorem four (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Near `0`, `1 - x⁴ > 0`. -/
private theorem near0 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + -x ^ 4 :=
  ((by fun_prop : Continuous fun x : ℝ => 1 + -x ^ 4).tendsto 0).eventually
    (lt_mem_nhds (by norm_num))

/-- 1.1.3.2 #27 fails over `ℝ` at `a = 1`, `b = -1`, `x = 0`: the integrand `x² / (1 - x⁴)^(5/4)`
is defined near `0`, and the integrand `(x² (1 - x⁴)^(1/4))⁻¹` of its integral is not defined
  at `0`. -/
theorem rubi1132r27_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r27.HoldsF .real := by
  intro h
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_1_3_2.rubi1132r27.conditions Rubi.Section1_1_3_2.rubi1132r27.body
      Rubi.Section1_1_3_2.rubi1132r27.result Rubi.Section1_1_3_2.rubi1132r27.integrals at h
  have h' := h (fun s => if s = "a" then 1 else if s = "b" then -1 else 0) ?_ 0 ?_
  · simp [Rubi.Section1_1_3_2.rubi1132r27, DefinedF, evalF, recEnv] at h'
    simp only [PowerCalc.real.pow_neg_one, pow_r, def_r, four] at h'
    have h0 := h'.1.2.self_of_nhds
    norm_num at h0
  · simp [Rubi.Section1_1_3_2.rubi1132r27, CondF, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one]
    show -(1 : ℝ)⁻¹ < 0
    norm_num
  · simp [Rubi.Section1_1_3_2.rubi1132r27, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one, pow_r, def_r, four]
    exact ⟨near0.mono fun x hx => Or.inr (Or.inl hx),
      near0.mono fun x hx => Or.inl (Real.rpow_pos_of_pos hx _).ne'⟩

/-- 1.1.3.2 #36 fails over `ℝ` at `a = 1`, `b = -1`, `x = 0`: the integrand `x² / (1 - x⁴)^(1/4)`
is defined near `0`, and the integrand `(x² (1 - x⁴)^(1/4))⁻¹` of its integral is not defined
  at `0`. -/
theorem rubi1132r36_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r36.HoldsF .real := by
  intro h
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    Rubi.Section1_1_3_2.rubi1132r36.conditions Rubi.Section1_1_3_2.rubi1132r36.body
      Rubi.Section1_1_3_2.rubi1132r36.result Rubi.Section1_1_3_2.rubi1132r36.integrals at h
  have h' := h (fun s => if s = "a" then 1 else if s = "b" then -1 else 0) ?_ 0 ?_
  · simp [Rubi.Section1_1_3_2.rubi1132r36, DefinedF, evalF, recEnv] at h'
    simp only [PowerCalc.real.pow_neg_one, pow_r, def_r, four] at h'
    have h0 := h'.1.2.self_of_nhds
    norm_num at h0
  · simp [Rubi.Section1_1_3_2.rubi1132r36, CondF, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one]
    show -(1 : ℝ)⁻¹ < 0
    norm_num
  · simp [Rubi.Section1_1_3_2.rubi1132r36, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one, pow_r, def_r, four]
    exact ⟨near0.mono fun x hx => Or.inr (Or.inl hx),
      near0.mono fun x hx => Or.inl (Real.rpow_pos_of_pos hx _).ne'⟩

end OSR.Rubi.Section1StatedCounterexamplesI
