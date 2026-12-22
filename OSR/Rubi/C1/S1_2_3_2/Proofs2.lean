module

public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_2

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.3.2 #39 fails over `ℝ` at `b = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule34_fractional_counterexample_real : ¬rule34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule34 h (by simp [rule34, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [rule34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule34, h0, h0.ne', pow_pos h0 2])
  real_defined [rule34] at hΦ

/-- 1.2.3.2 #24 fails over `ℝ` at `n = 0` and `n2 = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule35_fractional_counterexample_real : ¬rule35.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    rule35 h (by simp [rule35, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rule35])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule35, h0, h0.ne', pow_pos h0 2])
  real_defined [rule35] at hΦ

end

end OSR.Rubi.S1_2_3_2
