module

public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.3.4 #82 fails over `ℝ` at `a = 0`, `n2 = 2`, `p = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule82_fractional_counterexample_real : ¬listRule82.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule82 h (by simp [listRule82, List.lookup])
    (fun s => if s = "a" then 0 else if s = "n2" then 2 else if s = "p" then -3 else 1)
    (by real_defined [listRule82])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule82, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule82] at hΦ

/-- 1.2.3.4 #119 fails over `ℝ` at `d = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule119_fractional_counterexample_real : ¬listRule119.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule119 h (by simp [listRule119, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [listRule119])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule119, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule119] at hΦ

/-- 1.2.3.4 #81 fails over `ℝ` at `n = 0` and `n2 = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule81_fractional_counterexample_real : ¬listRule81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule81 h (by simp [listRule81, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else if s = "p" then -2 else 1)
    (by real_defined [listRule81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule81, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule81] at hΦ

/-- 1.2.3.4 #120 fails over `ℝ` at `a = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule120_fractional_counterexample_real : ¬listRule120.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule120 h (by simp [listRule120, List.lookup])
    (fun s => if s = "a" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [listRule120])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule120, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule120] at hΦ

end

end OSR.Rubi.S1_2_3_4
