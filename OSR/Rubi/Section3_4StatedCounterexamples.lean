module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section3_1_4
public import OSR.Rubi.Stated.Section4_1_1_2
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_3_2_1
public import OSR.Rubi.Stated.Section4_3_3_1
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_1_4
public import OSR.Rubi.Stated.Section4_5_2_1
public import OSR.Rubi.Stated.Section4_5_3_1

@[expose] public section

/-! # RUBI chapters 3 and 4: logarithms and trigonometric functions, more rules, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section3_4StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

private theorem pow_four (v : ℝ) : PowerExt.real.pow v 4 = v ^ 4 := by
  change v ^ (4 : ℝ) = v ^ 4
  rw [← Real.rpow_natCast]
  norm_num

private theorem near_facts {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    (0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4) ∧ 0 < v ^ 3 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 4 * v ^ 2 ∧
      0 < (v - 1 / 2) * (2 - v) := by
  have h0 : 0 < v := by linarith
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨⟨h0, h3, h4⟩, by positivity, by nlinarith, by nlinarith,
    mul_pos (by linarith) (by linarith)⟩

/-- Close polynomial inequalities in `v`, for `1/2 < v < 2`, and the facts on square roots that
follow from them. The argument is `near_facts`. -/
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 4.5.1.2 #57 fails over `ℝ` at `f = 0`, `b = 2`, `m = -2`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4512r57_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r57.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r57 h (by simp [Rubi.Section4_5_1_2.rubi4512r57, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else if s = "m" then -2 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r57])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r57, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r57] at hΦ

/-- 4.5.3.1 #37 fails over `ℝ` at `b = 0` and `f = 0`, `m = 1 / 2`, `n = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4531r37_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r37 h (by simp [Rubi.Section4_5_3_1.rubi4531r37, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "m" then 1 / 2 else if s = "n"
      then -3 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r37])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r37, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r37] at hΦ

/-- 4.5.1.2 #58 fails over `ℝ` at `f = 0`, `b = 2`, `m = -2`, `n = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4512r58_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r58.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r58 h (by simp [Rubi.Section4_5_1_2.rubi4512r58, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else if s = "m" then -2 else if s = "n" then
      3 / 2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r58])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r58, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r58] at hΦ

/-- 4.5.2.1 #38 fails over `ℝ` at `c = 0` and `f = 0`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r38_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r38.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_5_2_1.rubi4521r38 h (by simp [Rubi.Section4_5_2_1.rubi4521r38, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r38])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r38, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_2_1.rubi4521r38] at hΦ

/-- 4.1.2.1 #66 fails over `ℝ` at `f = 0`, `a = 5`, `d = 3 / 2`, `m = -2`, `n = 3 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi4121r66_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r66 h (by simp [Rubi.Section4_1_2_1.rubi4121r66, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else if s = "d" ∨ s = "n" then 3 / 2 else if
      s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r66])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r66, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r66] at hΦ

/-- 4.1.2.2 #31 fails over `ℝ` at `f = 0`, `a = 2`, `m = -2`, `p = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r31_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r31 h (by simp [Rubi.Section4_1_2_2.rubi4122r31, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -2 else if s = "p" then
      4 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r31] at hΦ

/-- 4.1.2.2 #58 fails over `ℝ` at `a = 0` and `f = 0`, `m = -3`, `n = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4122r58_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r58.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r58 h (by simp [Rubi.Section4_1_2_2.rubi4122r58, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" ∨ s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r58])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r58, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r58] at hΦ

/-- 4.3.3.1 #21 fails over `ℝ` at `f = 0`, `d = 3 / 2`, `m = -2`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4331r21_counterexample_holdsF_real : ¬Rubi.Section4_3_3_1.rubi4331r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_3_1.rubi4331r21 h (by simp [Rubi.Section4_3_3_1.rubi4331r21, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then 3 / 2 else if s = "m" then -2 else if s = "n"
      then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_3_3_1.rubi4331r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_3_1.rubi4331r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_3_1.rubi4331r21] at hΦ

/-- 4.5.1.4 #13 fails over `ℝ` at `b = 0` and `d = 0`, `m = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4514r13_counterexample_holdsF_real : ¬Rubi.Section4_5_1_4.rubi4514r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_4.rubi4514r13 h (by simp [Rubi.Section4_5_1_4.rubi4514r13, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then 3 / 2 else 1)
    (by real_defined [Rubi.Section4_5_1_4.rubi4514r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_4.rubi4514r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_4.rubi4514r13] at hΦ

/-- 4.5.3.1 #24 fails over `ℝ` at `f = 0`, `B = 5`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r24_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r24 h (by simp [Rubi.Section4_5_3_1.rubi4531r24, List.lookup])
    (fun s => if s = "f" then 0 else if s = "B" then 5 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r24] at hΦ

/-- 4.1.1.2 #14 fails over `ℝ` at `f = 0`, `m = -3`, `p = 3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r14_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r14 h (by simp [Rubi.Section4_1_1_2.rubi4112r14, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else if s = "p" then 3 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r14] at hΦ

/-- 4.1.1.2 #24 fails over `ℝ` at `f = 0`, `b = 2`, `m = 1 / 2`, `p = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4112r24_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r24 h (by simp [Rubi.Section4_1_1_2.rubi4112r24, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else if s = "m" then 1 / 2 else if s = "p"
      then -2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r24] at hΦ

/-- 4.3.2.1 #45 fails over `ℝ` at `f = 0`, `a = 5`, `m = -2`, `n = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4321r45_counterexample_holdsF_real : ¬Rubi.Section4_3_2_1.rubi4321r45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_2_1.rubi4321r45 h (by simp [Rubi.Section4_3_2_1.rubi4321r45, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else if s = "m" then -2 else if s = "n" then
      3 / 2 else 1)
    (by real_defined [Rubi.Section4_3_2_1.rubi4321r45])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_2_1.rubi4321r45, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_2_1.rubi4321r45] at hΦ

/-- 3.1.4 #15 fails over `ℝ` at `d1 = 0` and `d2 = 0`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi314r15_counterexample_holdsF_real : ¬Rubi.Section3_1_4.rubi314r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section3_1_4.rubi314r15 h (by simp [Rubi.Section3_1_4.rubi314r15, List.lookup])
    (fun s => if s = "d1" then 0 else if s = "d2" then 0 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section3_1_4.rubi314r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section3_1_4.rubi314r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section3_1_4.rubi314r15] at hΦ

end OSR.Rubi.Section3_4StatedCounterexamples
