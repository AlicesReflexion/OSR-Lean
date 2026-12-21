module

public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_8

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 1.1.3.8 #1 fails over `ℝ` at `a = 0` and `e = 0`, `m = -3 / 4`, `q = 1 / 4`, `r = 3 / 4`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rule1_fractional_counterexample_real : ¬rule1.HoldsF .real := by
  intro h
  have hΦ := plain_defined rule1 h
    (fun s => if s = "a" then 0 else if s = "e" then 0 else if s = "m" then -3 / 4 else if s = "q"
      then 1 / 4 else if s = "r" then 3 / 4 else 1)
    (by real_defined [rule1, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds, S1.defs_more, S1.more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule1, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats, S1.thirds,
        S1.defs_more, S1.more_vals])
  real_defined [rule1, substAtF, List.lookup, S1.section1StatedCounterexamplesH_root_one, S1.section1StatedCounterexamplesH_halves, S1.section1StatedCounterexamplesH_rats,
    S1.thirds, S1.defs_more, S1.more_vals] at hΦ

end

end OSR.Rubi.S1_1_3_8
