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
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.3.4 #7 fails over `ℝ` at `n = 0` and `n2 = 0`, `m = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rule7_fractional_counterexample_real : ¬rule7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule7 h (by simp [rule7, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else if s = "m" then -1 else 1)
    (by real_defined [rule7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule7, h0, h0.ne', pow_pos h0 2])
  real_defined [rule7] at hΦ

/-- 1.2.3.4 #8 fails over `ℝ` at `d = 0` and `n = 0` and `n2 = 0` and `p = 0`, `m = -1`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rule8_fractional_counterexample_real : ¬rule8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    rule8 h (by simp [rule8, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 0 else if s = "n2" then 0 else if s = "p" then
      0 else if s = "m" then -1 else 1)
    (by real_defined [rule8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule8, h0, h0.ne', pow_pos h0 2])
  real_defined [rule8] at hΦ

end

end OSR.Rubi.S1_2_3_4
