module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_1_4
public import OSR.Rubi.Stated.Section1_1_1_7
public import OSR.Rubi.Stated.Section1_1_2_2
public import OSR.Rubi.Stated.Section1_1_2_3
public import OSR.Rubi.Stated.Section1_1_2_4

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, sections 1.1.1 and 1.1.2, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesA

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.2 #10 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1112c10_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.r1112c10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_1_2.r1112c10 h (by simp [Rubi.Section1_1_1_2.r1112c10, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_2.r1112c10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.r1112c10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_2.r1112c10] at hΦ

/-- 1.1.1.3 #2 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c2_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c2.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_1_1_3.r1113c2 h
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c2] at hΦ

/-- 1.1.1.3 #9 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c9_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c9 h (by simp [Rubi.Section1_1_1_3.r1113c9, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c9])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c9, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c9] at hΦ

/-- 1.1.1.3 #14 fails over `ℝ` at `d = 0`, `p = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c14_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c14 h (by simp [Rubi.Section1_1_1_3.r1113c14, List.lookup])
    (fun s => if s = "d" then 0 else if s = "p" then 5 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c14] at hΦ

/-- 1.1.1.3 #30 fails over `ℝ` at `f = 0`, `m = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c30_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c30 h (by simp [Rubi.Section1_1_1_3.r1113c30, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c30] at hΦ

/-- 1.1.1.3 #33 fails over `ℝ` at `f = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c33_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c33 h (by simp [Rubi.Section1_1_1_3.r1113c33, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c33] at hΦ

/-- 1.1.1.3 #40 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c40_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c40.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c40 h (by simp [Rubi.Section1_1_1_3.r1113c40, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c40])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c40, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c40] at hΦ

/-- 1.1.1.3 #45 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c45_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c45 h (by simp [Rubi.Section1_1_1_3.r1113c45, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c45])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c45, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c45] at hΦ

/-- 1.1.1.3 #61 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c61_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c61 h (by simp [Rubi.Section1_1_1_3.r1113c61, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c61])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c61, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c61] at hΦ

/-- 1.1.1.3 #69 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c69_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_1_3.r1113c69 h (by simp [Rubi.Section1_1_1_3.r1113c69, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c69])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c69, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c69] at hΦ

/-- 1.1.1.3 #29 fails over `ℝ` at `f = 0`, `m = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r29_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.rubi1113r29 h (by simp [Rubi.Section1_1_1_3.rubi1113r29, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r29])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r29, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.rubi1113r29] at hΦ

/-- 1.1.1.4 #4 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c4_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c4 h (by simp [Rubi.Section1_1_1_4.r1114c4, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c4] at hΦ

/-- 1.1.1.4 #6 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c6_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c6 h (by simp [Rubi.Section1_1_1_4.r1114c6, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c6] at hΦ

/-- 1.1.1.4 #9 fails over `ℝ` at `d = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c9_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c9 h (by simp [Rubi.Section1_1_1_4.r1114c9, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c9])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c9, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c9] at hΦ

/-- 1.1.1.4 #11 fails over `ℝ` at `d = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c11_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c11 h (by simp [Rubi.Section1_1_1_4.r1114c11, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c11] at hΦ

/-- 1.1.1.4 #13 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c13_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c13 h (by simp [Rubi.Section1_1_1_4.r1114c13, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c13] at hΦ

/-- 1.1.1.4 #20 fails over `ℝ` at `b = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c20_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c20 h (by simp [Rubi.Section1_1_1_4.r1114c20, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c20] at hΦ

/-- 1.1.1.4 #22 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c22_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c22 h (by simp [Rubi.Section1_1_1_4.r1114c22, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c22] at hΦ

/-- 1.1.1.4 #24 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c24_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c24 h (by simp [Rubi.Section1_1_1_4.r1114c24, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c24] at hΦ

/-- 1.1.1.4 #31 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c31_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_1_4.r1114c31 h (by simp [Rubi.Section1_1_1_4.r1114c31, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c31] at hΦ

/-- 1.1.1.4 #33 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c33_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c33 h (by simp [Rubi.Section1_1_1_4.r1114c33, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c33] at hΦ

/-- 1.1.1.4 #36 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c36_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c36 h (by simp [Rubi.Section1_1_1_4.r1114c36, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c36, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c36] at hΦ

/-- 1.1.1.4 #39 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c39_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c39 h (by simp [Rubi.Section1_1_1_4.r1114c39, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c39])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c39, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c39] at hΦ

/-- 1.1.1.4 #9 fails over `ℝ` at `d = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r9_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r9 h (by simp [Rubi.Section1_1_1_4.rubi1114r9, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r9])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r9, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r9] at hΦ

/-- 1.1.1.4 #13 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r13_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r13 h (by simp [Rubi.Section1_1_1_4.rubi1114r13, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r13] at hΦ

/-- 1.1.1.4 #22 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r22_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r22 h (by simp [Rubi.Section1_1_1_4.rubi1114r22, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r22] at hΦ

/-- 1.1.1.4 #32 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r32_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r32 h (by simp [Rubi.Section1_1_1_4.rubi1114r32, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r32] at hΦ

/-- 1.1.1.4 #38 fails over `ℝ` at `f = 0`, `p = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r38_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r38.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r38 h (by simp [Rubi.Section1_1_1_4.rubi1114r38, List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r38])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r38, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r38] at hΦ

/-- 1.1.1.7 #13 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1117r13_counterexample_holdsF_real : ¬Rubi.Section1_1_1_7.rubi1117r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_7.rubi1117r13 h (by simp [Rubi.Section1_1_1_7.rubi1117r13, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_7.rubi1117r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_7.rubi1117r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_7.rubi1117r13] at hΦ

/-- 1.1.1.7 #19 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1117r19_counterexample_holdsF_real : ¬Rubi.Section1_1_1_7.rubi1117r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_7.rubi1117r19 h (by simp [Rubi.Section1_1_1_7.rubi1117r19, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_7.rubi1117r19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_7.rubi1117r19, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_7.rubi1117r19] at hΦ

/-- 1.1.2.2 #8 fails over `ℝ` at `a = 0`, `p = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1122r8_counterexample_holdsF_real : ¬Rubi.Section1_1_2_2.rubi1122r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_2.rubi1122r8 h (by simp [Rubi.Section1_1_2_2.rubi1122r8, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_2.rubi1122r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_2.rubi1122r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_2.rubi1122r8] at hΦ

/-- 1.1.2.3 #33 fails over `ℝ` at `a = 0`, `p = -3`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1123r33_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1123r33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_3.rubi1123r33 h (by simp [Rubi.Section1_1_2_3.rubi1123r33, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1123r33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1123r33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_3.rubi1123r33] at hΦ

/-- 1.1.2.4 #28 fails over `ℝ` at `a = 0` and `c = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1124r28_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1124r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1124r28 h (by simp [Rubi.Section1_1_2_4.rubi1124r28, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1124r28])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1124r28, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1124r28] at hΦ

/-- 1.1.2.4 #43 fails over `ℝ` at `a = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1124r43_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1124r43.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1124r43 h (by simp [Rubi.Section1_1_2_4.rubi1124r43, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1124r43])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1124r43, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1124r43] at hΦ

/-- 1.1.3.4 #21 fails over `ℝ` at `a = 0`, `m = -2`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1134r21_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1134r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1134r21 h (by simp [Rubi.Section1_1_2_4.rubi1134r21, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" ∨ s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1134r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1134r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1134r21] at hΦ

/-- 1.1.1.3 #6 fails over `ℝ` at `some = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c6_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c6 h (by simp [Rubi.Section1_1_1_3.r1113c6, List.lookup])
    (fun s => if s = "some" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c6] at hΦ

/-- 1.1.1.3 #10 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c10_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c10.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_1_1_3.r1113c10 h
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c10] at hΦ

/-- 1.1.1.3 #15 fails over `ℝ` at `d = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c15_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c15 h (by simp [Rubi.Section1_1_1_3.r1113c15, List.lookup])
    (fun s => if s = "d" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c15] at hΦ

/-- 1.1.1.3 #20 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c20_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c20 h (by simp [Rubi.Section1_1_1_3.r1113c20, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c20] at hΦ

/-- 1.1.1.3 #28 fails over `ℝ` at `d = 0`, `m = -3`, `n = 2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c28_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c28 h (by simp [Rubi.Section1_1_1_3.r1113c28, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -3 else if s = "n" then 2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c28])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c28, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c28] at hΦ

/-- 1.1.1.3 #32 fails over `ℝ` at `f = 0`, `m = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c32_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c32 h (by simp [Rubi.Section1_1_1_3.r1113c32, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c32] at hΦ

/-- 1.1.1.3 #34 fails over `ℝ` at `f = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c34_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c34 h (by simp [Rubi.Section1_1_1_3.r1113c34, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c34, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c34] at hΦ

/-- 1.1.1.3 #41 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c41_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c41.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c41 h (by simp [Rubi.Section1_1_1_3.r1113c41, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c41])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c41, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c41] at hΦ

/-- 1.1.1.3 #48 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c48_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c48 h (by simp [Rubi.Section1_1_1_3.r1113c48, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c48])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c48, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c48] at hΦ

/-- 1.1.1.3 #54 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c54_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c54.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c54 h (by simp [Rubi.Section1_1_1_3.r1113c54, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c54])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c54, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c54] at hΦ

/-- 1.1.1.3 #68 fails over `ℝ` at `b = 0` and `d = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c68_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c68.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_1_3.r1113c68 h (by simp [Rubi.Section1_1_1_3.r1113c68, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c68])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c68, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c68] at hΦ

/-- 1.1.1.3 #6 fails over `ℝ` at `some = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r6_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.rubi1113r6 h (by simp [Rubi.Section1_1_1_3.rubi1113r6, List.lookup])
    (fun s => if s = "some" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.rubi1113r6] at hΦ

/-- 1.1.1.3 #31 fails over `ℝ` at `f = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r31_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.rubi1113r31 h (by simp [Rubi.Section1_1_1_3.rubi1113r31, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.rubi1113r31] at hΦ

/-- 1.1.1.4 #10 fails over `ℝ` at `d = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c10_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c10 h (by simp [Rubi.Section1_1_1_4.r1114c10, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c10] at hΦ

/-- 1.1.1.4 #12 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c12_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c12 h (by simp [Rubi.Section1_1_1_4.r1114c12, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c12, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c12] at hΦ

/-- 1.1.1.4 #17 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c17_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c17 h (by simp [Rubi.Section1_1_1_4.r1114c17, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c17] at hΦ

/-- 1.1.1.4 #21 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c21_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c21 h (by simp [Rubi.Section1_1_1_4.r1114c21, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c21] at hΦ

/-- 1.1.1.4 #23 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c23_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c23 h (by simp [Rubi.Section1_1_1_4.r1114c23, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c23, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c23] at hΦ

/-- 1.1.1.4 #25 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c25_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_1_4.r1114c25 h (by simp [Rubi.Section1_1_1_4.r1114c25, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c25] at hΦ

/-- 1.1.1.4 #27 fails over `ℝ` at `h = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c27_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c27 h (by simp [Rubi.Section1_1_1_4.r1114c27, List.lookup])
    (fun s => if s = "h" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c27])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c27, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c27] at hΦ

/-- 1.1.1.4 #35 fails over `ℝ` at `h = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c35_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c35.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c35 h (by simp [Rubi.Section1_1_1_4.r1114c35, List.lookup])
    (fun s => if s = "h" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c35])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c35, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c35] at hΦ

/-- 1.1.1.4 #40 fails over `ℝ` at `f = 0`, `p = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c40_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c40.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.r1114c40 h (by simp [Rubi.Section1_1_1_4.r1114c40, List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c40])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c40, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.r1114c40] at hΦ

/-- 1.1.1.4 #11 fails over `ℝ` at `d = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r11_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r11 h (by simp [Rubi.Section1_1_1_4.rubi1114r11, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r11] at hΦ

/-- 1.1.1.4 #20 fails over `ℝ` at `b = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r20_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r20 h (by simp [Rubi.Section1_1_1_4.rubi1114r20, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r20] at hΦ

/-- 1.1.1.4 #24 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r24_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r24 h (by simp [Rubi.Section1_1_1_4.rubi1114r24, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r24] at hΦ

/-- 1.1.1.4 #27 fails over `ℝ` at `h = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r27_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r27 h (by simp [Rubi.Section1_1_1_4.rubi1114r27, List.lookup])
    (fun s => if s = "h" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r27])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r27, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r27] at hΦ

/-- 1.1.1.4 #34 fails over `ℝ` at `h = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r34_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r34 h (by simp [Rubi.Section1_1_1_4.rubi1114r34, List.lookup])
    (fun s => if s = "h" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r34, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r34] at hΦ

/-- 1.1.1.4 #37 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r37_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_4.rubi1114r37 h (by simp [Rubi.Section1_1_1_4.rubi1114r37, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r37])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r37, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_4.rubi1114r37] at hΦ

/-- 1.1.1.7 #6 fails over `ℝ` at `f = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1117c6_counterexample_holdsF_real : ¬Rubi.Section1_1_1_7.r1117c6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_7.r1117c6 h (by simp [Rubi.Section1_1_1_7.r1117c6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section1_1_1_7.r1117c6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_7.r1117c6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_7.r1117c6] at hΦ

/-- 1.1.1.7 #18 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1117r18_counterexample_holdsF_real : ¬Rubi.Section1_1_1_7.rubi1117r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_7.rubi1117r18 h (by simp [Rubi.Section1_1_1_7.rubi1117r18, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_7.rubi1117r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_7.rubi1117r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_7.rubi1117r18] at hΦ

/-- 1.1.1.7 #11 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1117r11_counterexample_holdsF_real : ¬Rubi.Section1_1_1_7.rubi1117r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_7.rubi1117r11 h (by simp [Rubi.Section1_1_1_7.rubi1117r11, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_7.rubi1117r11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_7.rubi1117r11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_7.rubi1117r11] at hΦ

/-- 1.1.2.2 #7 fails over `ℝ` at `a = 0`, `p = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1122r7_counterexample_holdsF_real : ¬Rubi.Section1_1_2_2.rubi1122r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_2.rubi1122r7 h (by simp [Rubi.Section1_1_2_2.rubi1122r7, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_2.rubi1122r7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_2.rubi1122r7, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_2.rubi1122r7] at hΦ

/-- 1.1.2.2 #36 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1122r36_counterexample_holdsF_real : ¬Rubi.Section1_1_2_2.rubi1122r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_2.rubi1122r36 h (by simp [Rubi.Section1_1_2_2.rubi1122r36, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_2.rubi1122r36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_2.rubi1122r36, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_2.rubi1122r36] at hΦ

/-- 1.1.2.3 #24 fails over `ℝ` at `a = 0` and `c = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1123r24_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1123r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_3.rubi1123r24 h (by simp [Rubi.Section1_1_2_3.rubi1123r24, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1123r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1123r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_3.rubi1123r24] at hΦ

/-- 1.1.2.3 #30 fails over `ℝ` at `a = 0`, `p = -2`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1123r30_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1123r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_3.rubi1123r30 h (by simp [Rubi.Section1_1_2_3.rubi1123r30, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1123r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1123r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_3.rubi1123r30] at hΦ

/-- 1.1.2.3 #65 fails over `ℝ` at `a = 0` and `b = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1123r65_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1123r65.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_3.rubi1123r65 h (by simp [Rubi.Section1_1_2_3.rubi1123r65, List.lookup])
    (fun s => if s = "a" then 0 else if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1123r65])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1123r65, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_3.rubi1123r65] at hΦ

/-- 1.1.2.4 #42 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1124r42_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1124r42.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1124r42 h (by simp [Rubi.Section1_1_2_4.rubi1124r42, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1124r42])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1124r42, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1124r42] at hΦ

/-- 1.1.3.4 #20 fails over `ℝ` at `b = 0`, `m = 4`, `p = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1134r20_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1134r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1134r20 h (by simp [Rubi.Section1_1_2_4.rubi1134r20, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then 4 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1134r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1134r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1134r20] at hΦ

/-- 1.1.2.4 #49 fails over `ℝ` at `a = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1124r49_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1124r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1124r49 h (by simp [Rubi.Section1_1_2_4.rubi1124r49, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1124r49])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1124r49, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1124r49] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesA
