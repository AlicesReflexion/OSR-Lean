module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section4_1_0_1
public import OSR.Rubi.Stated.Section4_1_0_2
public import OSR.Rubi.Stated.Section4_1_0_3
public import OSR.Rubi.Stated.Section4_1_12
public import OSR.Rubi.Stated.Section4_1_1_1
public import OSR.Rubi.Stated.Section4_1_1_2
public import OSR.Rubi.Stated.Section4_1_1_3
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_2_3
public import OSR.Rubi.Stated.Section4_1_3_1
public import OSR.Rubi.Stated.Section4_1_4_1
public import OSR.Rubi.Stated.Section4_1_4_2
public import OSR.Rubi.Stated.Section4_1_5
public import OSR.Rubi.Stated.Section4_3_10
public import OSR.Rubi.Stated.Section4_3_1_1
public import OSR.Rubi.Stated.Section4_3_1_2
public import OSR.Rubi.Stated.Section4_3_2_1
public import OSR.Rubi.Stated.Section4_3_3_1
public import OSR.Rubi.Stated.Section4_3_4_2
public import OSR.Rubi.Stated.Section4_5_1_1
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_1_3
public import OSR.Rubi.Stated.Section4_5_1_4
public import OSR.Rubi.Stated.Section4_5_3_1
public import OSR.Rubi.Stated.Section4_5_4_1
public import OSR.Rubi.Stated.Section4_5_4_2
public import OSR.Rubi.Stated.Section4_7_7
public import OSR.Rubi.Stated.Section4_7_8

@[expose] public section

/-! # RUBI chapter 4: trigonometric functions, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section4StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 4.1.0.1 #2 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r2_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_0_1.rubi4101r2 h (by simp [Rubi.Section4_1_0_1.rubi4101r2, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r2] at hΦ

/-- 4.1.0.1 #18 fails over `ℝ` at `f = 0`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r18_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_1.rubi4101r18 h (by simp [Rubi.Section4_1_0_1.rubi4101r18, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r18] at hΦ

/-- 4.1.0.2 #7 fails over `ℝ` at `f = 0`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r7_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_2.rubi4102r7 h (by simp [Rubi.Section4_1_0_2.rubi4102r7, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r7, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r7] at hΦ

/-- 4.1.0.3 #4 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4103r4_counterexample_holdsF_real : ¬Rubi.Section4_1_0_3.rubi4103r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_0_3.rubi4103r4 h (by simp [Rubi.Section4_1_0_3.rubi4103r4, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_0_3.rubi4103r4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_3.rubi4103r4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_3.rubi4103r4] at hΦ

/-- 4.1.1.2 #1 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r1_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_2.rubi4112r1 h (by simp [Rubi.Section4_1_1_2.rubi4112r1, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r1, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r1] at hΦ

/-- 4.1.1.2 #16 fails over `ℝ` at `f = 0`, `p = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r16_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r16 h (by simp [Rubi.Section4_1_1_2.rubi4112r16, List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then 4 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r16] at hΦ

/-- 4.1.1.2 #36 fails over `ℝ` at `b = 0` and `f = 0` and `m = 0` and `some = 0`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi4112r36_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_2.rubi4112r36 h (by simp [Rubi.Section4_1_1_2.rubi4112r36, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "m" then 0 else if s = "some"
      then 0 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r36, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r36] at hΦ

/-- 4.1.2.1 #21 fails over `ℝ` at `f = 0`, `b = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r21_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r21 h (by simp [Rubi.Section4_1_2_1.rubi4121r21, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r21] at hΦ

/-- 4.1.2.1 #39 fails over `ℝ` at `f = 0`, `d = 3`, `n = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r39_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r39 h (by simp [Rubi.Section4_1_2_1.rubi4121r39, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then 3 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r39])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r39, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r39] at hΦ

/-- 4.1.2.2 #5 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r5_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_2_2.rubi4122r5 h (by simp [Rubi.Section4_1_2_2.rubi4122r5, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r5])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r5, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r5] at hΦ

/-- 4.1.2.2 #63 fails over `ℝ` at `f = 0`, `b = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r63_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r63 h (by simp [Rubi.Section4_1_2_2.rubi4122r63, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 5 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r63])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r63, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r63] at hΦ

/-- 4.1.3.1 #11 fails over `ℝ` at `c = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4131r11_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_3_1.rubi4131r11 h (by simp [Rubi.Section4_1_3_1.rubi4131r11, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_3_1.rubi4131r11] at hΦ

/-- 4.1.3.1 #38 fails over `ℝ` at `a = 0` and `f = 0`, `d = 3`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4131r38_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r38.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_3_1.rubi4131r38 h (by simp [Rubi.Section4_1_3_1.rubi4131r38, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "d" then 3 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r38])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r38, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_3_1.rubi4131r38] at hΦ

/-- 4.1.12 #73 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r73_counterexample_holdsF_real : ¬Rubi.Section4_1_12.rubi4112r73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_12.rubi4112r73 h (by simp [Rubi.Section4_1_12.rubi4112r73, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_12.rubi4112r73])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_12.rubi4112r73, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_12.rubi4112r73] at hΦ

/-- 4.3.3.1 #20 fails over `ℝ` at `f = 0`, `a = 2`, `m = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4331r20_counterexample_holdsF_real : ¬Rubi.Section4_3_3_1.rubi4331r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_3_1.rubi4331r20 h (by simp [Rubi.Section4_3_3_1.rubi4331r20, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section4_3_3_1.rubi4331r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_3_1.rubi4331r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_3_1.rubi4331r20] at hΦ

/-- 4.3.4.2 #19 fails over `ℝ` at `f = 0`, `a = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4342r19_counterexample_holdsF_real : ¬Rubi.Section4_3_4_2.rubi4342r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_4_2.rubi4342r19 h (by simp [Rubi.Section4_3_4_2.rubi4342r19, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_3_4_2.rubi4342r19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_4_2.rubi4342r19, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_4_2.rubi4342r19] at hΦ

/-- 4.3.10 #6 fails over `ℝ` at `f = 0`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4310r6_counterexample_holdsF_real : ¬Rubi.Section4_3_10.rubi4310r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_10.rubi4310r6 h (by simp [Rubi.Section4_3_10.rubi4310r6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_3_10.rubi4310r6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_10.rubi4310r6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_10.rubi4310r6] at hΦ

/-- 4.5.1.1 #1 fails over `ℝ` at `d = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4511r1_counterexample_holdsF_real : ¬Rubi.Section4_5_1_1.rubi4511r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_5_1_1.rubi4511r1 h (by simp [Rubi.Section4_5_1_1.rubi4511r1, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_1.rubi4511r1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_1.rubi4511r1, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_1.rubi4511r1] at hΦ

/-- 4.5.1.2 #10 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r10_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r10 h (by simp [Rubi.Section4_5_1_2.rubi4512r10, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r10] at hΦ

/-- 4.5.1.2 #25 fails over `ℝ` at `f = 0` and `n = 0`, `m = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r25_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r25 h (by simp [Rubi.Section4_5_1_2.rubi4512r25, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r25] at hΦ

/-- 4.5.1.2 #31 fails over `ℝ` at `f = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r31_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r31 h (by simp [Rubi.Section4_5_1_2.rubi4512r31, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r31] at hΦ

/-- 4.5.1.2 #61 fails over `ℝ` at `a = 0` and `f = 0`, `m = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r61_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r61 h (by simp [Rubi.Section4_5_1_2.rubi4512r61, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r61])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r61, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r61] at hΦ

/-- 4.5.3.1 #36 fails over `ℝ` at `f = 0`, `a = 3 / 2`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r36_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r36 h (by simp [Rubi.Section4_5_3_1.rubi4531r36, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 / 2 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r36, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r36] at hΦ

/-- 4.5.4.2 #29 fails over `ℝ` at `f = 0`, `a = 2`, `m = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4542r29_counterexample_holdsF_real : ¬Rubi.Section4_5_4_2.rubi4542r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_2.rubi4542r29 h (by simp [Rubi.Section4_5_4_2.rubi4542r29, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_4_2.rubi4542r29])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_2.rubi4542r29, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_2.rubi4542r29] at hΦ

/-- 4.7.7 #7 fails over `ℝ` at `e = 0`, `F = 5`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi477r7_counterexample_holdsF_real : ¬Rubi.Section4_7_7.rubi477r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_7_7.rubi477r7 h (by simp [Rubi.Section4_7_7.rubi477r7, List.lookup])
    (fun s => if s = "e" then 0 else if s = "F" then 5 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_7_7.rubi477r7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_7.rubi477r7, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_7.rubi477r7] at hΦ

/-- 4.7.8 #32 fails over `ℝ` at `b = 0` and `n = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi478r32_counterexample_holdsF_real : ¬Rubi.Section4_7_8.rubi478r32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_7_8.rubi478r32 h (by simp [Rubi.Section4_7_8.rubi478r32, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n" then 0 else 1)
    (by real_defined [Rubi.Section4_7_8.rubi478r32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_8.rubi478r32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_8.rubi478r32] at hΦ

/-- 4.1.0.1 #3 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r3_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_0_1.rubi4101r3 h (by simp [Rubi.Section4_1_0_1.rubi4101r3, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r3])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r3, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r3] at hΦ

/-- 4.1.0.1 #19 fails over `ℝ` at `f = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r19_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_1.rubi4101r19 h (by simp [Rubi.Section4_1_0_1.rubi4101r19, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r19, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r19] at hΦ

/-- 4.1.0.2 #3 fails over `ℝ` at `f = 0`, `m = -3`, `n = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r3_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_2.rubi4102r3 h (by simp [Rubi.Section4_1_0_2.rubi4102r3, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r3])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r3, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r3] at hΦ

/-- 4.1.0.2 #8 fails over `ℝ` at `f = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r8_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_2.rubi4102r8 h (by simp [Rubi.Section4_1_0_2.rubi4102r8, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r8] at hΦ

/-- 4.1.0.2 #16 fails over `ℝ` at `f = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r16_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_0_2.rubi4102r16 h (by simp [Rubi.Section4_1_0_2.rubi4102r16, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r16] at hΦ

/-- 4.1.0.3 #5 fails over `ℝ` at `f = 0`, `m = 3`, `n = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4103r5_counterexample_holdsF_real : ¬Rubi.Section4_1_0_3.rubi4103r5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_3.rubi4103r5 h (by simp [Rubi.Section4_1_0_3.rubi4103r5, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_1_0_3.rubi4103r5])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_3.rubi4103r5, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_3.rubi4103r5] at hΦ

/-- 4.1.1.1 #14 fails over `ℝ` at `d = 0`, `n = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4111r14_counterexample_holdsF_real : ¬Rubi.Section4_1_1_1.rubi4111r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_1.rubi4111r14 h (by simp [Rubi.Section4_1_1_1.rubi4111r14, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 3 / 2 else 1)
    (by real_defined [Rubi.Section4_1_1_1.rubi4111r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_1.rubi4111r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_1.rubi4111r14] at hΦ

/-- 4.1.1.2 #2 fails over `ℝ` at `f = 0`, `a = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r2_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_2.rubi4112r2 h (by simp [Rubi.Section4_1_1_2.rubi4112r2, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r2] at hΦ

/-- 4.1.1.2 #10 fails over `ℝ` at `f = 0`, `m = 2`, `p = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r10_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r10 h (by simp [Rubi.Section4_1_1_2.rubi4112r10, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 2 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r10] at hΦ

/-- 4.1.1.2 #29 fails over `ℝ` at `f = 0`, `b = 4`, `p = 5`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r29_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r29 h (by simp [Rubi.Section4_1_1_2.rubi4112r29, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 4 else if s = "p" then 5 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r29])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r29, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r29] at hΦ

/-- 4.1.1.3 #2 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r2_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_3.rubi4113r2 h (by simp [Rubi.Section4_1_1_3.rubi4113r2, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_3.rubi4113r2] at hΦ

/-- 4.1.1.3 #16 fails over `ℝ` at `f = 0`, `a = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r16_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_3.rubi4113r16 h (by simp [Rubi.Section4_1_1_3.rubi4113r16, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_3.rubi4113r16] at hΦ

/-- 4.1.2.2 #20 fails over `ℝ` at `f = 0`, `d = -1`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r20_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r20 h (by simp [Rubi.Section4_1_2_2.rubi4122r20, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then -1 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r20] at hΦ

/-- 4.1.2.2 #59 fails over `ℝ` at `f = 0`, `b = 4`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r59_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r59.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r59 h (by simp [Rubi.Section4_1_2_2.rubi4122r59, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 4 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r59])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r59, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r59] at hΦ

/-- 4.1.2.2 #64 fails over `ℝ` at `f = 0`, `a = 2`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r64_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r64.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r64 h (by simp [Rubi.Section4_1_2_2.rubi4122r64, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r64])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r64, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r64] at hΦ

/-- 4.1.2.3 #24 fails over `ℝ` at `c = 0` and `f = 0`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4123r24_counterexample_holdsF_real : ¬Rubi.Section4_1_2_3.rubi4123r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_2_3.rubi4123r24 h (by simp [Rubi.Section4_1_2_3.rubi4123r24, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_2_3.rubi4123r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_3.rubi4123r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_3.rubi4123r24] at hΦ

/-- 4.1.3.1 #12 fails over `ℝ` at `f = 0`, `d = 4`, `m = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4131r12_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_3_1.rubi4131r12 h (by simp [Rubi.Section4_1_3_1.rubi4131r12, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then 4 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r12, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_3_1.rubi4131r12] at hΦ

/-- 4.1.4.1 #4 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4141r4_counterexample_holdsF_real : ¬Rubi.Section4_1_4_1.rubi4141r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_4_1.rubi4141r4 h (by simp [Rubi.Section4_1_4_1.rubi4141r4, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_4_1.rubi4141r4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_1.rubi4141r4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_4_1.rubi4141r4] at hΦ

/-- 4.1.4.2 #21 fails over `ℝ` at `c = 0` and `f = 0`, `a = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r21_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_4_2.rubi4142r21 h (by simp [Rubi.Section4_1_4_2.rubi4142r21, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else if s = "a" then 4 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_4_2.rubi4142r21] at hΦ

/-- 4.1.12 #74 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r74_counterexample_holdsF_real : ¬Rubi.Section4_1_12.rubi4112r74.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_12.rubi4112r74 h (by simp [Rubi.Section4_1_12.rubi4112r74, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_12.rubi4112r74])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_12.rubi4112r74, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_12.rubi4112r74] at hΦ

/-- 4.3.2.1 #47 fails over `ℝ` at `f = 0`, `b = 4`, `m = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4321r47_counterexample_holdsF_real : ¬Rubi.Section4_3_2_1.rubi4321r47.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_2_1.rubi4321r47 h (by simp [Rubi.Section4_3_2_1.rubi4321r47, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 4 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_3_2_1.rubi4321r47])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_2_1.rubi4321r47, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_2_1.rubi4321r47] at hΦ

/-- 4.5.1.1 #2 fails over `ℝ` at `d = 0`, `n = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4511r2_counterexample_holdsF_real : ¬Rubi.Section4_5_1_1.rubi4511r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_1.rubi4511r2 h (by simp [Rubi.Section4_5_1_1.rubi4511r2, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 5 else 1)
    (by real_defined [Rubi.Section4_5_1_1.rubi4511r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_1.rubi4511r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_1.rubi4511r2] at hΦ

/-- 4.5.1.2 #11 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r11_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r11 h (by simp [Rubi.Section4_5_1_2.rubi4512r11, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r11] at hΦ

/-- 4.5.1.2 #27 fails over `ℝ` at `f = 0`, `m = 4`, `n = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r27_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r27 h (by simp [Rubi.Section4_5_1_2.rubi4512r27, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 4 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r27])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r27, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r27] at hΦ

/-- 4.5.1.2 #32 fails over `ℝ` at `f = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r32_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r32 h (by simp [Rubi.Section4_5_1_2.rubi4512r32, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r32] at hΦ

/-- 4.5.1.2 #56 fails over `ℝ` at `a = 0` and `f = 0`, `m = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r56_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r56.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r56 h (by simp [Rubi.Section4_5_1_2.rubi4512r56, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r56])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r56, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r56] at hΦ

/-- 4.5.1.2 #79 fails over `ℝ` at `f = 0`, `b = 3`, `n = 5`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r79_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r79.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r79 h (by simp [Rubi.Section4_5_1_2.rubi4512r79, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "n" then 5 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r79])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r79, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r79] at hΦ

/-- 4.5.1.4 #4 fails over `ℝ` at `d = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4514r4_counterexample_holdsF_real : ¬Rubi.Section4_5_1_4.rubi4514r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_4.rubi4514r4 h (by simp [Rubi.Section4_5_1_4.rubi4514r4, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_1_4.rubi4514r4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_4.rubi4514r4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_4.rubi4514r4] at hΦ

/-- 4.5.3.1 #17 fails over `ℝ` at `f = 0`, `A = -1`, `m = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r17_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r17 h (by simp [Rubi.Section4_5_3_1.rubi4531r17, List.lookup])
    (fun s => if s = "f" then 0 else if s = "A" then -1 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r17] at hΦ

/-- 4.5.3.1 #25 fails over `ℝ` at `f = 0`, `B = 3 / 2`, `m = -1`, `n = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4531r25_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r25 h (by simp [Rubi.Section4_5_3_1.rubi4531r25, List.lookup])
    (fun s => if s = "f" then 0 else if s = "B" then 3 / 2 else if s = "m" then -1 else if s = "n"
      then -3 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r25] at hΦ

/-- 4.5.4.2 #7 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4542r7_counterexample_holdsF_real : ¬Rubi.Section4_5_4_2.rubi4542r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_2.rubi4542r7 h (by simp [Rubi.Section4_5_4_2.rubi4542r7, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_4_2.rubi4542r7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_2.rubi4542r7, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_2.rubi4542r7] at hΦ

/-- 4.5.4.2 #30 fails over `ℝ` at `f = 0`, `a = 2`, `m = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4542r30_counterexample_holdsF_real : ¬Rubi.Section4_5_4_2.rubi4542r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_2.rubi4542r30 h (by simp [Rubi.Section4_5_4_2.rubi4542r30, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_4_2.rubi4542r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_2.rubi4542r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_2.rubi4542r30] at hΦ

/-- 4.7.7 #8 fails over `ℝ` at `e = 0`, `F = 5`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi477r8_counterexample_holdsF_real : ¬Rubi.Section4_7_7.rubi477r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_7_7.rubi477r8 h (by simp [Rubi.Section4_7_7.rubi477r8, List.lookup])
    (fun s => if s = "e" then 0 else if s = "F" then 5 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_7_7.rubi477r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_7.rubi477r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_7.rubi477r8] at hΦ

/-- 4.7.8 #44 fails over `ℝ` at `b = 0` and `n = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi478r44_counterexample_holdsF_real : ¬Rubi.Section4_7_8.rubi478r44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_7_8.rubi478r44 h (by simp [Rubi.Section4_7_8.rubi478r44, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n" then 0 else 1)
    (by real_defined [Rubi.Section4_7_8.rubi478r44])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_8.rubi478r44, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_8.rubi478r44] at hΦ

/-- 4.1.0.1 #15 fails over `ℝ` at `f = 0`, `m = 2`, `n = 3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r15_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_1.rubi4101r15 h (by simp [Rubi.Section4_1_0_1.rubi4101r15, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 2 else if s = "n" then 3 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r15] at hΦ

/-- 4.1.0.1 #20 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r20_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_1.rubi4101r20 h (by simp [Rubi.Section4_1_0_1.rubi4101r20, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r20] at hΦ

/-- 4.1.0.2 #4 fails over `ℝ` at `f = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r4_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_2.rubi4102r4 h (by simp [Rubi.Section4_1_0_2.rubi4102r4, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r4] at hΦ

/-- 4.1.0.2 #17 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r17_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_0_2.rubi4102r17 h (by simp [Rubi.Section4_1_0_2.rubi4102r17, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r17] at hΦ

/-- 4.1.0.3 #6 fails over `ℝ` at `f = 0`, `m = -3`, `n = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4103r6_counterexample_holdsF_real : ¬Rubi.Section4_1_0_3.rubi4103r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_3.rubi4103r6 h (by simp [Rubi.Section4_1_0_3.rubi4103r6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_1_0_3.rubi4103r6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_3.rubi4103r6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_3.rubi4103r6] at hΦ

/-- 4.1.1.2 #5 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r5_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r5.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section4_1_1_2.rubi4112r5 h
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r5])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r5, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r5] at hΦ

/-- 4.1.1.2 #13 fails over `ℝ` at `f = 0`, `m = -3`, `p = 5`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r13_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r13 h (by simp [Rubi.Section4_1_1_2.rubi4112r13, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else if s = "p" then 5 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r13] at hΦ

/-- 4.1.1.2 #30 fails over `ℝ` at `b = 0` and `f = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r30_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r30 h (by simp [Rubi.Section4_1_1_2.rubi4112r30, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r30] at hΦ

/-- 4.1.1.3 #19 fails over `ℝ` at `f = 0`, `b = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r19_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_3.rubi4113r19 h (by simp [Rubi.Section4_1_1_3.rubi4113r19, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r19, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_3.rubi4113r19] at hΦ

/-- 4.1.2.2 #24 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r24_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r24 h (by simp [Rubi.Section4_1_2_2.rubi4122r24, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r24] at hΦ

/-- 4.1.2.2 #32 fails over `ℝ` at `f = 0`, `a = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r32_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r32 h (by simp [Rubi.Section4_1_2_2.rubi4122r32, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r32] at hΦ

/-- 4.1.2.2 #60 fails over `ℝ` at `a = 0` and `f = 0`, `m = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r60_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r60 h (by simp [Rubi.Section4_1_2_2.rubi4122r60, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r60, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r60] at hΦ

/-- 4.1.2.2 #95 fails over `ℝ` at `f = 0`, `a = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r95_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r95.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_2_2.rubi4122r95 h (by simp [Rubi.Section4_1_2_2.rubi4122r95, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 4 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r95])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r95, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r95] at hΦ

/-- 4.1.3.1 #25 fails over `ℝ` at `f = 0`, `a = 5`, `d = 3`, `m = 5`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4131r25_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_3_1.rubi4131r25 h (by simp [Rubi.Section4_1_3_1.rubi4131r25, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" ∨ s = "m" then 5 else if s = "d" then 3 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_3_1.rubi4131r25] at hΦ

/-- 4.1.4.2 #22 fails over `ℝ` at `f = 0`, `a = 2`, `d = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r22_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_4_2.rubi4142r22 h (by simp [Rubi.Section4_1_4_2.rubi4142r22, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "d" then 4 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_4_2.rubi4142r22] at hΦ

/-- 4.1.4.2 #27 fails over `ℝ` at `b = 0` and `f = 0`, `c = 3`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r27_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_4_2.rubi4142r27 h (by simp [Rubi.Section4_1_4_2.rubi4142r27, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "c" then 3 else if s = "m" then
      -3 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r27])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r27, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_4_2.rubi4142r27] at hΦ

/-- 4.3.1.1 #2 fails over `ℝ` at `d = 0`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4311r2_counterexample_holdsF_real : ¬Rubi.Section4_3_1_1.rubi4311r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_1_1.rubi4311r2 h (by simp [Rubi.Section4_3_1_1.rubi4311r2, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_3_1_1.rubi4311r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_1_1.rubi4311r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_1_1.rubi4311r2] at hΦ

/-- 4.3.3.1 #22 fails over `ℝ` at `f = 0`, `a = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4331r22_counterexample_holdsF_real : ¬Rubi.Section4_3_3_1.rubi4331r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_3_1.rubi4331r22 h (by simp [Rubi.Section4_3_3_1.rubi4331r22, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_3_3_1.rubi4331r22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_3_1.rubi4331r22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_3_1.rubi4331r22] at hΦ

/-- 4.3.4.2 #16 fails over `ℝ` at `f = 0`, `a = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4342r16_counterexample_holdsF_real : ¬Rubi.Section4_3_4_2.rubi4342r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_4_2.rubi4342r16 h (by simp [Rubi.Section4_3_4_2.rubi4342r16, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 else 1)
    (by real_defined [Rubi.Section4_3_4_2.rubi4342r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_4_2.rubi4342r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_4_2.rubi4342r16] at hΦ

/-- 4.5.1.2 #13 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r13_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r13 h (by simp [Rubi.Section4_5_1_2.rubi4512r13, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r13] at hΦ

/-- 4.5.1.2 #28 fails over `ℝ` at `f = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r28_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r28 h (by simp [Rubi.Section4_5_1_2.rubi4512r28, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r28])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r28, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r28] at hΦ

/-- 4.5.1.2 #33 fails over `ℝ` at `f = 0`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r33_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r33 h (by simp [Rubi.Section4_5_1_2.rubi4512r33, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r33] at hΦ

/-- 4.5.3.1 #19 fails over `ℝ` at `A = 0` and `f = 0` and `n = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r19_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r19.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section4_5_3_1.rubi4531r19 h
    (fun s => if s = "A" then 0 else if s = "f" then 0 else if s = "n" then 0 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r19, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r19] at hΦ

/-- 4.5.3.1 #31 fails over `ℝ` at `a = 0` and `f = 0`, `m = 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r31_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r31 h (by simp [Rubi.Section4_5_3_1.rubi4531r31, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 2 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r31] at hΦ

/-- 4.5.3.1 #38 fails over `ℝ` at `f = 0`, `b = 5`, `n = 2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r38_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r38.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r38 h (by simp [Rubi.Section4_5_3_1.rubi4531r38, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 5 else if s = "n" then 2 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r38])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r38, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r38] at hΦ

/-- 4.5.4.2 #8 fails over `ℝ` at `f = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4542r8_counterexample_holdsF_real : ¬Rubi.Section4_5_4_2.rubi4542r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_2.rubi4542r8 h (by simp [Rubi.Section4_5_4_2.rubi4542r8, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_5_4_2.rubi4542r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_2.rubi4542r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_2.rubi4542r8] at hΦ

/-- 4.7.7 #15 fails over `ℝ` at `e = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi477r15_counterexample_holdsF_real : ¬Rubi.Section4_7_7.rubi477r15.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section4_7_7.rubi477r15 h
    (fun s => if s = "e" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_7_7.rubi477r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_7.rubi477r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_7.rubi477r15] at hΦ

/-- 4.1.0.1 #16 fails over `ℝ` at `f = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r16_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_1.rubi4101r16 h (by simp [Rubi.Section4_1_0_1.rubi4101r16, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r16] at hΦ

/-- 4.1.1.2 #6 fails over `ℝ` at `f = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r6_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r6 h (by simp [Rubi.Section4_1_1_2.rubi4112r6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r6] at hΦ

/-- 4.1.1.2 #21 fails over `ℝ` at `f = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r21_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r21 h (by simp [Rubi.Section4_1_1_2.rubi4112r21, List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r21] at hΦ

/-- 4.1.1.2 #38 fails over `ℝ` at `f = 0`, `b = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r38_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r38.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_2.rubi4112r38 h (by simp [Rubi.Section4_1_1_2.rubi4112r38, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r38])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r38, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r38] at hΦ

/-- 4.1.1.3 #20 fails over `ℝ` at `f = 0`, `b = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r20_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_3.rubi4113r20 h (by simp [Rubi.Section4_1_1_3.rubi4113r20, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_3.rubi4113r20] at hΦ

/-- 4.1.2.1 #37 fails over `ℝ` at `f = 0`, `c = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r37_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r37 h (by simp [Rubi.Section4_1_2_1.rubi4121r37, List.lookup])
    (fun s => if s = "f" then 0 else if s = "c" then 4 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r37])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r37, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r37] at hΦ

/-- 4.1.2.1 #69 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, `m = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4121r69_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r69 h (by simp [Rubi.Section4_1_2_1.rubi4121r69, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else if s = "m" then
      -2 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r69])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r69, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r69] at hΦ

/-- 4.1.2.2 #14 fails over `ℝ` at `f = 0`, `d = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r14_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r14 h (by simp [Rubi.Section4_1_2_2.rubi4122r14, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then -1 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r14] at hΦ

/-- 4.1.2.2 #27 fails over `ℝ` at `f = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r27_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r27 h (by simp [Rubi.Section4_1_2_2.rubi4122r27, List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r27])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r27, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r27] at hΦ

/-- 4.1.2.2 #61 fails over `ℝ` at `b = 0` and `f = 0`, `n = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r61_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r61 h (by simp [Rubi.Section4_1_2_2.rubi4122r61, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r61])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r61, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r61] at hΦ

/-- 4.1.4.2 #28 fails over `ℝ` at `a = 0` and `f = 0`, `c = 3`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r28_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_4_2.rubi4142r28 h (by simp [Rubi.Section4_1_4_2.rubi4142r28, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "c" then 3 else if s = "m" then
      -3 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r28])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r28, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_4_2.rubi4142r28] at hΦ

/-- 4.1.5 #2 fails over `ℝ` at `d = 0`, `n = 5`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi415r2_counterexample_holdsF_real : ¬Rubi.Section4_1_5.rubi415r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_5.rubi415r2 h (by simp [Rubi.Section4_1_5.rubi415r2, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 5 else 1)
    (by real_defined [Rubi.Section4_1_5.rubi415r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_5.rubi415r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_5.rubi415r2] at hΦ

/-- 4.3.4.2 #17 fails over `ℝ` at `f = 0`, `b = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4342r17_counterexample_holdsF_real : ¬Rubi.Section4_3_4_2.rubi4342r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_4_2.rubi4342r17 h (by simp [Rubi.Section4_3_4_2.rubi4342r17, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else 1)
    (by real_defined [Rubi.Section4_3_4_2.rubi4342r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_4_2.rubi4342r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_4_2.rubi4342r17] at hΦ

/-- 4.5.1.2 #17 fails over `ℝ` at `f = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r17_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r17 h (by simp [Rubi.Section4_5_1_2.rubi4512r17, List.lookup])
    (fun s => if s = "f" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r17] at hΦ

/-- 4.5.1.2 #34 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r34_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r34 h (by simp [Rubi.Section4_5_1_2.rubi4512r34, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r34, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r34] at hΦ

/-- 4.5.1.2 #44 fails over `ℝ` at `a = 0` and `f = 0`, `m = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r44_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r44 h (by simp [Rubi.Section4_5_1_2.rubi4512r44, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r44])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r44, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r44] at hΦ

/-- 4.5.1.2 #69 fails over `ℝ` at `a = 0` and `f = 0`, `n = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r69_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r69 h (by simp [Rubi.Section4_5_1_2.rubi4512r69, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r69])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r69, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r69] at hΦ

/-- 4.5.1.3 #2 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4513r2_counterexample_holdsF_real : ¬Rubi.Section4_5_1_3.rubi4513r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_5_1_3.rubi4513r2 h (by simp [Rubi.Section4_5_1_3.rubi4513r2, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_1_3.rubi4513r2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_3.rubi4513r2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_3.rubi4513r2] at hΦ

/-- 4.5.3.1 #5 fails over `ℝ` at `f = 0`, `A = 4`, `m = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r5_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r5 h (by simp [Rubi.Section4_5_3_1.rubi4531r5, List.lookup])
    (fun s => if s = "f" then 0 else if s = "A" then 4 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r5])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r5, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r5] at hΦ

/-- 4.5.3.1 #20 fails over `ℝ` at `f = 0`, `A = -3`, `n = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r20_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r20 h (by simp [Rubi.Section4_5_3_1.rubi4531r20, List.lookup])
    (fun s => if s = "f" then 0 else if s = "A" then -3 else if s = "n" then -1 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r20] at hΦ

/-- 4.5.4.1 #17 fails over `ℝ` at `f = 0`, `a = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4541r17_counterexample_holdsF_real : ¬Rubi.Section4_5_4_1.rubi4541r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_1.rubi4541r17 h (by simp [Rubi.Section4_5_4_1.rubi4541r17, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 4 else 1)
    (by real_defined [Rubi.Section4_5_4_1.rubi4541r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_1.rubi4541r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_1.rubi4541r17] at hΦ

/-- 4.5.4.2 #13 fails over `ℝ` at `f = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4542r13_counterexample_holdsF_real : ¬Rubi.Section4_5_4_2.rubi4542r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_2.rubi4542r13 h (by simp [Rubi.Section4_5_4_2.rubi4542r13, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_5_4_2.rubi4542r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_2.rubi4542r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_2.rubi4542r13] at hΦ

/-- 4.7.7 #16 fails over `ℝ` at `e = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi477r16_counterexample_holdsF_real : ¬Rubi.Section4_7_7.rubi477r16.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section4_7_7.rubi477r16 h
    (fun s => if s = "e" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_7_7.rubi477r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_7.rubi477r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_7.rubi477r16] at hΦ

/-- 4.7.8 #15 fails over `ℝ` at `b = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi478r15_counterexample_holdsF_real : ¬Rubi.Section4_7_8.rubi478r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_7_8.rubi478r15 h (by simp [Rubi.Section4_7_8.rubi478r15, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_7_8.rubi478r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_8.rubi478r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_7_8.rubi478r15] at hΦ

/-- 4.1.0.1 #17 fails over `ℝ` at `f = 0`, `m = -2`, `n = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4101r17_counterexample_holdsF_real : ¬Rubi.Section4_1_0_1.rubi4101r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_1.rubi4101r17 h (by simp [Rubi.Section4_1_0_1.rubi4101r17, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_0_1.rubi4101r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_1.rubi4101r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_1.rubi4101r17] at hΦ

/-- 4.1.0.2 #6 fails over `ℝ` at `f = 0`, `m = 3`, `n = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r6_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_0_2.rubi4102r6 h (by simp [Rubi.Section4_1_0_2.rubi4102r6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r6, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_2.rubi4102r6] at hΦ

/-- 4.1.0.3 #3 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4103r3_counterexample_holdsF_real : ¬Rubi.Section4_1_0_3.rubi4103r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_0_3.rubi4103r3 h (by simp [Rubi.Section4_1_0_3.rubi4103r3, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_0_3.rubi4103r3])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_3.rubi4103r3, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_0_3.rubi4103r3] at hΦ

/-- 4.1.1.2 #8 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r8_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r8 h (by simp [Rubi.Section4_1_1_2.rubi4112r8, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r8] at hΦ

/-- 4.1.1.2 #15 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r15_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r15 h (by simp [Rubi.Section4_1_1_2.rubi4112r15, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r15] at hΦ

/-- 4.1.1.2 #39 fails over `ℝ` at `f = 0`, `b = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r39_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_1_2.rubi4112r39 h (by simp [Rubi.Section4_1_1_2.rubi4112r39, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r39])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r39, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_2.rubi4112r39] at hΦ

/-- 4.1.1.3 #21 fails over `ℝ` at `a = 0` and `f = 0`, `m = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r21_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_3.rubi4113r21 h (by simp [Rubi.Section4_1_1_3.rubi4113r21, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_1_3.rubi4113r21] at hΦ

/-- 4.1.2.1 #11 fails over `ℝ` at `f = 0`, `b = -1`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r11_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r11 h (by simp [Rubi.Section4_1_2_1.rubi4121r11, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then -1 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r11] at hΦ

/-- 4.1.2.1 #60 fails over `ℝ` at `f = 0`, `a = 3`, `d = 2`, `m = 4`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r60_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r60 h (by simp [Rubi.Section4_1_2_1.rubi4121r60, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 else if s = "d" then 2 else if s = "m" then
      4 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r60, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_1.rubi4121r60] at hΦ

/-- 4.1.2.2 #4 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r4_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_1_2_2.rubi4122r4 h (by simp [Rubi.Section4_1_2_2.rubi4122r4, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r4] at hΦ

/-- 4.1.2.2 #62 fails over `ℝ` at `b = 0` and `f = 0`, `n = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r62_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r62.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r62 h (by simp [Rubi.Section4_1_2_2.rubi4122r62, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r62])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r62, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_2_2.rubi4122r62] at hΦ

/-- 4.1.3.1 #10 fails over `ℝ` at `f = 0`, `d = 3`, `n = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4131r10_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_3_1.rubi4131r10 h (by simp [Rubi.Section4_1_3_1.rubi4131r10, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then 3 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_1_3_1.rubi4131r10] at hΦ

/-- 4.3.1.2 #28 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r4312c28_counterexample_holdsF_real : ¬Rubi.Section4_3_1_2.r4312c28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_3_1_2.r4312c28 h (by simp [Rubi.Section4_3_1_2.r4312c28, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_3_1_2.r4312c28])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_1_2.r4312c28, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_1_2.r4312c28] at hΦ

/-- 4.3.2.1 #44 fails over `ℝ` at `f = 0`, `b = 3`, `m = 3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4321r44_counterexample_holdsF_real : ¬Rubi.Section4_3_2_1.rubi4321r44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_2_1.rubi4321r44 h (by simp [Rubi.Section4_3_2_1.rubi4321r44, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" ∨ s = "m" then 3 else 1)
    (by real_defined [Rubi.Section4_3_2_1.rubi4321r44])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_2_1.rubi4321r44, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_2_1.rubi4321r44] at hΦ

/-- 4.3.4.2 #18 fails over `ℝ` at `b = 0` and `f = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4342r18_counterexample_holdsF_real : ¬Rubi.Section4_3_4_2.rubi4342r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_4_2.rubi4342r18 h (by simp [Rubi.Section4_3_4_2.rubi4342r18, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_3_4_2.rubi4342r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_4_2.rubi4342r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_3_4_2.rubi4342r18] at hΦ

/-- 4.5.1.2 #24 fails over `ℝ` at `f = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r24_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r24 h (by simp [Rubi.Section4_5_1_2.rubi4512r24, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r24] at hΦ

/-- 4.5.1.2 #47 fails over `ℝ` at `f = 0`, `b = 3`, `m = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r47_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r47.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r47 h (by simp [Rubi.Section4_5_1_2.rubi4512r47, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r47])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r47, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_2.rubi4512r47] at hΦ

/-- 4.5.1.4 #1 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4514r1_counterexample_holdsF_real : ¬Rubi.Section4_5_1_4.rubi4514r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_5_1_4.rubi4514r1 h (by simp [Rubi.Section4_5_1_4.rubi4514r1, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section4_5_1_4.rubi4514r1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_4.rubi4514r1, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_1_4.rubi4514r1] at hΦ

/-- 4.5.3.1 #13 fails over `ℝ` at `f = 0`, `A = 4`, `m = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r13_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r13 h (by simp [Rubi.Section4_5_3_1.rubi4531r13, List.lookup])
    (fun s => if s = "f" then 0 else if s = "A" then 4 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r13] at hΦ

/-- 4.5.3.1 #21 fails over `ℝ` at `f = 0`, `A = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r21_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r21 h (by simp [Rubi.Section4_5_3_1.rubi4531r21, List.lookup])
    (fun s => if s = "f" then 0 else if s = "A" then 2 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r21] at hΦ

/-- 4.5.3.1 #35 fails over `ℝ` at `f = 0`, `a = 2`, `m = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4531r35_counterexample_holdsF_real : ¬Rubi.Section4_5_3_1.rubi4531r35.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_3_1.rubi4531r35 h (by simp [Rubi.Section4_5_3_1.rubi4531r35, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 2 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_3_1.rubi4531r35])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_3_1.rubi4531r35, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_3_1.rubi4531r35] at hΦ

/-- 4.5.4.2 #14 fails over `ℝ` at `f = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4542r14_counterexample_holdsF_real : ¬Rubi.Section4_5_4_2.rubi4542r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_4_2.rubi4542r14 h (by simp [Rubi.Section4_5_4_2.rubi4542r14, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_5_4_2.rubi4542r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_4_2.rubi4542r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section4_5_4_2.rubi4542r14] at hΦ

end OSR.Rubi.Section4StatedCounterexamples
