module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section2_3
public import OSR.Rubi.Stated.Section3_2_1
public import OSR.Rubi.Stated.Section6_7_7
public import OSR.Rubi.Stated.Section6_7_8
public import OSR.Rubi.Stated.Section6_7_9

@[expose] public section

/-! # RUBI chapters 2, 3 and 6: exponentials, logarithms and hyperbolic functions, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section2_3_6StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 2.3 #8 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r8_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r8.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section2_3.rubi23r8 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r8] at hΦ

/-- 2.3 #15 fails over `ℝ` at `d = 0`, `n = 4`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r15_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r15 h (by simp [Rubi.Section2_3.rubi23r15, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r15] at hΦ

/-- 2.3 #16 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r16_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r16 h (by simp [Rubi.Section2_3.rubi23r16, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r16] at hΦ

/-- 2.3 #18 fails over `ℝ` at `d = 0`, `m = -3`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r18_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r18 h (by simp [Rubi.Section2_3.rubi23r18, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r18] at hΦ

/-- 2.3 #25 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r25_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r25 h (by simp [Rubi.Section2_3.rubi23r25, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r25] at hΦ

/-- 2.3 #31 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r31_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r31 h (by simp [Rubi.Section2_3.rubi23r31, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r31] at hΦ

/-- 2.3 #34 fails over `ℝ` at `h = 0`, `c = 5`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r34_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r34 h (by simp [Rubi.Section2_3.rubi23r34, List.lookup])
    (fun s => if s = "h" then 0 else if s = "c" then 5 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r34, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r34] at hΦ

/-- 2.3 #36 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r36_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r36 h (by simp [Rubi.Section2_3.rubi23r36, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r36, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r36] at hΦ

/-- 2.3 #43 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r43_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r43.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r43 h (by simp [Rubi.Section2_3.rubi23r43, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r43])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r43, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r43] at hΦ

/-- 2.3 #44 fails over `ℝ` at `e = 0`, `m = 4`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r44_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r44 h (by simp [Rubi.Section2_3.rubi23r44, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r44])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r44, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r44] at hΦ

/-- 2.3 #45 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r45_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r45 h (by simp [Rubi.Section2_3.rubi23r45, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r45])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r45, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r45] at hΦ

/-- 2.3 #48 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r48_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r48 h (by simp [Rubi.Section2_3.rubi23r48, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r48])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r48, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r48] at hΦ

/-- 2.3 #52 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r52_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r52.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r52 h (by simp [Rubi.Section2_3.rubi23r52, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r52])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r52, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r52] at hΦ

/-- 2.3 #69 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r69_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r69 h (by simp [Rubi.Section2_3.rubi23r69, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r69])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r69, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r69] at hΦ

/-- 2.3 #70 fails over `ℝ` at `e = 0` and `h = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r70_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r70.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r70 h (by simp [Rubi.Section2_3.rubi23r70, List.lookup])
    (fun s => if s = "e" then 0 else if s = "h" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r70])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r70, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r70] at hΦ

/-- 2.3 #71 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r71_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r71.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r71 h (by simp [Rubi.Section2_3.rubi23r71, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r71])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r71, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r71] at hΦ

/-- 2.3 #75 fails over `ℝ` at `e = 0` and `h = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r75_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r75.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section2_3.rubi23r75 h (by simp [Rubi.Section2_3.rubi23r75, List.lookup])
    (fun s => if s = "e" then 0 else if s = "h" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r75])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r75, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r75] at hΦ

/-- 2.3 #77 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r77_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r77.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r77 h (by simp [Rubi.Section2_3.rubi23r77, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r77])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r77, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r77] at hΦ

/-- 2.3 #79 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r79_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r79.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r79 h (by simp [Rubi.Section2_3.rubi23r79, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r79])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r79, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r79] at hΦ

/-- 2.3 #86 fails over `ℝ` at `C = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r86_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r86.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r86 h (by simp [Rubi.Section2_3.rubi23r86, List.lookup])
    (fun s => if s = "C" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r86])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r86, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r86] at hΦ

/-- 2.3 #87 fails over `ℝ` at `d = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi23r87_counterexample_holdsF_real : ¬Rubi.Section2_3.rubi23r87.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section2_3.rubi23r87 h (by simp [Rubi.Section2_3.rubi23r87, List.lookup])
    (fun s => if s = "d" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section2_3.rubi23r87])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section2_3.rubi23r87, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section2_3.rubi23r87] at hΦ

/-- 3.2.1 #14 fails over `ℝ` at `g = 0`, `b = 2`, `n = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi321r14_counterexample_holdsF_real : ¬Rubi.Section3_2_1.rubi321r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section3_2_1.rubi321r14 h (by simp [Rubi.Section3_2_1.rubi321r14, List.lookup])
    (fun s => if s = "g" then 0 else if s = "b" then 2 else if s = "n" then -1 else 1)
    (by real_defined [Rubi.Section3_2_1.rubi321r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section3_2_1.rubi321r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section3_2_1.rubi321r14] at hΦ

/-- 6.7.7 #8 fails over `ℝ` at `e = 0`, `F = 5`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi677r8_counterexample_holdsF_real : ¬Rubi.Section6_7_7.rubi677r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section6_7_7.rubi677r8 h (by simp [Rubi.Section6_7_7.rubi677r8, List.lookup])
    (fun s => if s = "e" then 0 else if s = "F" then 5 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section6_7_7.rubi677r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_7.rubi677r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_7.rubi677r8] at hΦ

/-- 6.7.7 #15 fails over `ℝ` at `e = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi677r15_counterexample_holdsF_real : ¬Rubi.Section6_7_7.rubi677r15.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section6_7_7.rubi677r15 h
    (fun s => if s = "e" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section6_7_7.rubi677r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_7.rubi677r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_7.rubi677r15] at hΦ

/-- 6.7.7 #16 fails over `ℝ` at `e = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi677r16_counterexample_holdsF_real : ¬Rubi.Section6_7_7.rubi677r16.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section6_7_7.rubi677r16 h
    (fun s => if s = "e" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section6_7_7.rubi677r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_7.rubi677r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_7.rubi677r16] at hΦ

/-- 6.7.7 #17 fails over `ℝ` at `a = 0` and `e = 0`, `F = 4`, `n = 3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi677r17_counterexample_holdsF_real : ¬Rubi.Section6_7_7.rubi677r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section6_7_7.rubi677r17 h (by simp [Rubi.Section6_7_7.rubi677r17, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 0 else if s = "F" then 4 else if s = "n" then
      3 else 1)
    (by real_defined [Rubi.Section6_7_7.rubi677r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_7.rubi677r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_7.rubi677r17] at hΦ

/-- 6.7.7 #18 fails over `ℝ` at `a = 0` and `e = 0`, `F = 4`, `n = 3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi677r18_counterexample_holdsF_real : ¬Rubi.Section6_7_7.rubi677r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section6_7_7.rubi677r18 h (by simp [Rubi.Section6_7_7.rubi677r18, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 0 else if s = "F" then 4 else if s = "n" then
      3 else 1)
    (by real_defined [Rubi.Section6_7_7.rubi677r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_7.rubi677r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_7.rubi677r18] at hΦ

/-- 6.7.8 #17 fails over `ℝ` at `b = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi678r17_counterexample_holdsF_real : ¬Rubi.Section6_7_8.rubi678r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section6_7_8.rubi678r17 h (by simp [Rubi.Section6_7_8.rubi678r17, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section6_7_8.rubi678r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_8.rubi678r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_8.rubi678r17] at hΦ

/-- 6.7.8 #45 fails over `ℝ` at `b = 0` and `n = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi678r45_counterexample_holdsF_real : ¬Rubi.Section6_7_8.rubi678r45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section6_7_8.rubi678r45 h (by simp [Rubi.Section6_7_8.rubi678r45, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n" then 0 else 1)
    (by real_defined [Rubi.Section6_7_8.rubi678r45])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_8.rubi678r45, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_8.rubi678r45] at hΦ

/-- 6.7.9 #5 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi679r5_counterexample_holdsF_real : ¬Rubi.Section6_7_9.rubi679r5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section6_7_9.rubi679r5 h (by simp [Rubi.Section6_7_9.rubi679r5, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section6_7_9.rubi679r5])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_9.rubi679r5, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_9.rubi679r5] at hΦ

/-- 6.7.9 #6 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi679r6_counterexample_holdsF_real : ¬Rubi.Section6_7_9.rubi679r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section6_7_9.rubi679r6 h (by simp [Rubi.Section6_7_9.rubi679r6, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section6_7_9.rubi679r6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section6_7_9.rubi679r6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section6_7_9.rubi679r6] at hΦ

end OSR.Rubi.Section2_3_6StatedCounterexamples
