module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_2_5
public import OSR.Rubi.Stated.Section1_1_2_6
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_1
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_1_3_4
public import OSR.Rubi.Stated.Section1_2_1_1

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, sections 1.1.2 to 1.1.4 and 1.2.1, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesB

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.3.5 #35 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r35_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r35.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_5.rubi1135r35 h (by simp [Rubi.Section1_1_2_5.rubi1135r35, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r35])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r35, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_5.rubi1135r35] at hΦ

/-- 1.1.2.6 #11 fails over `ℝ` at `c = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1126r11_counterexample_holdsF_real : ¬Rubi.Section1_1_2_6.rubi1126r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_6.rubi1126r11 h (by simp [Rubi.Section1_1_2_6.rubi1126r11, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_6.rubi1126r11])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_6.rubi1126r11, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_6.rubi1126r11] at hΦ

/-- 1.1.2.7 #21 fails over `ℝ` at `a = 0` and `c = 0`, `n = -2`, `p = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1127r21_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r21 h (by simp [Rubi.Section1_1_2_7.rubi1127r21, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "n" then -2 else if s = "p" then
      -1 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r21, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r21] at hΦ

/-- 1.2.1.2 #40 fails over `ℝ` at `c = 0` and `e = 0`, `m = 1 / 2`, `p = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1212r40_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1212r40.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1212r40 h (by simp [Rubi.Section1_1_2_7.rubi1212r40, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 1 / 2 else if s = "p"
      then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1212r40])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1212r40, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1212r40] at hΦ

/-- 1.1.2.7 #49 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r49_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r49 h (by simp [Rubi.Section1_1_2_7.rubi1127r49, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r49])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r49, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r49] at hΦ

/-- 1.1.2.7 #66 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r66_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_7.rubi1127r66 h (by simp [Rubi.Section1_1_2_7.rubi1127r66, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r66])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r66, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r66] at hΦ

/-- 1.1.2.8 #80 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r80_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r80.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r80 h (by simp [Rubi.Section1_1_2_8.rubi1128r80, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r80])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r80, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r80] at hΦ

/-- 1.1.2.8 #90 fails over `ℝ` at `a = 0` and `p = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r90_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r90.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r90 h (by simp [Rubi.Section1_1_2_8.rubi1128r90, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r90])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r90, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r90] at hΦ

/-- 1.1.2.8 #96 fails over `ℝ` at `d = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r96_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r96.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r96 h (by simp [Rubi.Section1_1_2_8.rubi1128r96, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r96])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r96, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r96] at hΦ

/-- 1.1.2.8 #29 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r29_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r29 h (by simp [Rubi.Section1_1_2_8.rubi1128r29, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r29])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r29, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r29] at hΦ

/-- 1.1.2.8 #103 fails over `ℝ` at `a = 0` and `d = 0`, `m = 1 / 2`, `p = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r103_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r103.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r103 h (by simp [Rubi.Section1_1_2_8.rubi1128r103, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then 1 / 2 else if s = "p"
      then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r103])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r103, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r103] at hΦ

/-- 1.1.2.8 #106 fails over `ℝ` at `a = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r106_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r106.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r106 h (by simp [Rubi.Section1_1_2_8.rubi1128r106, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r106])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r106, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r106] at hΦ

/-- 1.1.2.8 #115 fails over `ℝ` at `b = 0` and `d = 0`, `n = -2`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r115_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r115.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r115 h (by simp [Rubi.Section1_1_2_8.rubi1128r115, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "n" then -2 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r115])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r115, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r115] at hΦ

/-- 1.1.2.8 #120 fails over `ℝ` at `a = 0` and `c = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r120_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r120.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r120 h (by simp [Rubi.Section1_1_2_8.rubi1128r120, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r120])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r120, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r120] at hΦ

/-- 1.1.2.8 #122 fails over `ℝ` at `b = 0` and `d = 0`, `n = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r122_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r122.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r122 h (by simp [Rubi.Section1_1_2_8.rubi1128r122, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r122])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r122, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r122] at hΦ

/-- 1.1.2.8 #139 fails over `ℝ` at `d = 0`, `n = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r139_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r139.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r139 h (by simp [Rubi.Section1_1_2_8.rubi1128r139, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r139])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r139, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r139] at hΦ

/-- 1.1.2.8 #141 fails over `ℝ` at `d = 0` and `n = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r141_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r141.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r141 h (by simp [Rubi.Section1_1_2_8.rubi1128r141, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r141])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r141, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r141] at hΦ

/-- 1.1.2.8 #170 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r170_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r170.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r170 h (by simp [Rubi.Section1_1_2_8.rubi1128r170, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r170])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r170, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r170] at hΦ

/-- 1.1.2.8 #176 fails over `ℝ` at `a = 0` and `b = 0` and `c = 0`, `n = 1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1128r176_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r176.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r176 h (by simp [Rubi.Section1_1_2_8.rubi1128r176, List.lookup])
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "c" then 0 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r176])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r176, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r176] at hΦ

/-- 1.1.2.8 #178 fails over `ℝ` at `b = 0` and `c = 0`, `m = -3`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r178_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r178.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r178 h (by simp [Rubi.Section1_1_2_8.rubi1128r178, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then -3 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r178])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r178, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r178] at hΦ

/-- 1.1.2.9 #93 fails over `ℝ` at `e = 0`, `m = 1 / 2`, `n = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r93_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r93.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_9.rubi1129r93 h (by simp [Rubi.Section1_1_2_9.rubi1129r93, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then 1 / 2 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r93])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r93, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r93] at hΦ

/-- 1.1.2.9 #116 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r116_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r116.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r116 h (by simp [Rubi.Section1_1_2_9.rubi1129r116, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r116])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r116, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r116] at hΦ

/-- 1.1.2.9 #117 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r117_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r117.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r117 h (by simp [Rubi.Section1_1_2_9.rubi1129r117, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r117])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r117, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r117] at hΦ

/-- 1.1.2.9 #119 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r119_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r119.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r119 h (by simp [Rubi.Section1_1_2_9.rubi1129r119, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r119])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r119, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r119] at hΦ

/-- 1.1.2.9 #128 fails over `ℝ` at `a = 0` and `d = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r128_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r128.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r128 h (by simp [Rubi.Section1_1_2_9.rubi1129r128, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r128])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r128, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r128] at hΦ

/-- 1.1.2.9 #135 fails over `ℝ` at `c = 0` and `e = 0`, `n = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r135_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r135.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r135 h (by simp [Rubi.Section1_1_2_9.rubi1129r135, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r135])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r135, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r135] at hΦ

/-- 1.1.2.9 #148 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r148_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r148.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r148 h (by simp [Rubi.Section1_1_2_9.rubi1129r148, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r148])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r148, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r148] at hΦ

/-- 1.1.2.9 #155 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r155_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r155.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r155 h (by simp [Rubi.Section1_1_2_9.rubi1129r155, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r155])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r155, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r155] at hΦ

/-- 1.1.2.9 #157 fails over `ℝ` at `e = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r157_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r157.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r157 h (by simp [Rubi.Section1_1_2_9.rubi1129r157, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r157])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r157, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r157] at hΦ

/-- 1.1.2.9 #171 fails over `ℝ` at `c = 0`, `m = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r171_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r171.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r171 h (by simp [Rubi.Section1_1_2_9.rubi1129r171, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r171])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r171, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r171] at hΦ

/-- 1.1.2.9 #179 fails over `ℝ` at `e = 0`, `n = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r179_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r179.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r179 h (by simp [Rubi.Section1_1_2_9.rubi1129r179, List.lookup])
    (fun s => if s = "e" then 0 else if s = "n" then 3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r179])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r179, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r179] at hΦ

/-- 1.1.3.2 #13 fails over `ℝ` at `a = 0`, `m = 4`, `n = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1132r13_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_2.rubi1132r13 h (by simp [Rubi.Section1_1_3_2.rubi1132r13, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 4 else if s = "n" then -1 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.rubi1132r13] at hΦ

/-- 1.1.3.2 #15 fails over `ℝ` at `a = 0`, `m = 5`, `n = -3`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1132r15_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_2.rubi1132r15 h (by simp [Rubi.Section1_1_3_2.rubi1132r15, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 5 else if s = "n" ∨ s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.rubi1132r15] at hΦ

/-- 1.1.3.2 #76 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1132r76_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r76.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_2.rubi1132r76 h (by simp [Rubi.Section1_1_3_2.rubi1132r76, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r76])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r76, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.rubi1132r76] at hΦ

/-- 1.1.3.2 #97 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1132c97_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.r1132c97.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_3_2.r1132c97 h (by simp [Rubi.Section1_1_3_2.r1132c97, List.lookup])
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_2.r1132c97])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.r1132c97, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.r1132c97] at hΦ

/-- 1.1.3.3 #18 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1133c18_counterexample_holdsF_real : ¬Rubi.Section1_1_3_3.r1133c18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_3.r1133c18 h (by simp [Rubi.Section1_1_3_3.r1133c18, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_3.r1133c18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_3.r1133c18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_3.r1133c18] at hΦ

/-- 1.2.1.1 #17 fails over `ℝ` at `a = 0` and `b = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1211c17_counterexample_holdsF_real : ¬Rubi.Section1_2_1_1.r1211c17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_1.r1211c17 h (by simp [Rubi.Section1_2_1_1.r1211c17, List.lookup])
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_1.r1211c17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_1.r1211c17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_1.r1211c17] at hΦ

/-- 1.2.1.1 #23 fails over `ℝ` at `b = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1211c23_counterexample_holdsF_real : ¬Rubi.Section1_2_1_1.r1211c23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_1.r1211c23 h (by simp [Rubi.Section1_2_1_1.r1211c23, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_1.r1211c23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_1.r1211c23, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_1.r1211c23] at hΦ

/-- 1.1.2.7 #18 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r18_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r18 h (by simp [Rubi.Section1_1_2_7.rubi1127r18, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r18] at hΦ

/-- 1.1.2.7 #20 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r20_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r20 h (by simp [Rubi.Section1_1_2_7.rubi1127r20, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r20] at hΦ

/-- 1.1.2.7 #34 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r34_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r34 h (by simp [Rubi.Section1_1_2_7.rubi1127r34, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r34, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r34] at hΦ

/-- 1.1.2.7 #69 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r69_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_7.rubi1127r69 h (by simp [Rubi.Section1_1_2_7.rubi1127r69, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r69])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r69, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r69] at hΦ

/-- 1.1.2.7 #73 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r73_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_7.rubi1127r73 h (by simp [Rubi.Section1_1_2_7.rubi1127r73, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r73])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r73, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r73] at hΦ

/-- 1.1.2.8 #73 fails over `ℝ` at `d = 0`, `m = -3`, `n = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r73_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_8.rubi1128r73 h (by simp [Rubi.Section1_1_2_8.rubi1128r73, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -3 else if s = "n" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r73])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r73, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r73] at hΦ

/-- 1.1.2.8 #81 fails over `ℝ` at `d = 0`, `n = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r81_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r81 h (by simp [Rubi.Section1_1_2_8.rubi1128r81, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r81, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r81] at hΦ

/-- 1.1.2.8 #94 fails over `ℝ` at `a = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r94_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r94.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r94 h (by simp [Rubi.Section1_1_2_8.rubi1128r94, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r94])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r94, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r94] at hΦ

/-- 1.1.2.8 #98 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r98_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r98.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r98 h (by simp [Rubi.Section1_1_2_8.rubi1128r98, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r98])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r98, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r98] at hΦ

/-- 1.1.2.8 #104 fails over `ℝ` at `a = 0`, `m = -2`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r104_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r104.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r104 h (by simp [Rubi.Section1_1_2_8.rubi1128r104, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -2 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r104])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r104, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r104] at hΦ

/-- 1.1.2.8 #121 fails over `ℝ` at `a = 0` and `c = 0`, `n = -3`, `p = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r121_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r121.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r121 h (by simp [Rubi.Section1_1_2_8.rubi1128r121, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "n" then -3 else if s = "p" then
      3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r121])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r121, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r121] at hΦ

/-- 1.1.2.8 #130 fails over `ℝ` at `b = 0` and `d = 0`, `m = -3`, `p = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r130_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r130.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r130 h (by simp [Rubi.Section1_1_2_8.rubi1128r130, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -3 else if s = "p" then
      -1 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r130])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r130, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r130] at hΦ

/-- 1.1.2.8 #132 fails over `ℝ` at `b = 0` and `d = 0`, `m = 3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r132_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r132.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r132 h (by simp [Rubi.Section1_1_2_8.rubi1128r132, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then 3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r132])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r132, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r132] at hΦ

/-- 1.1.2.8 #138 fails over `ℝ` at `c = 0`, `n = -1`, `p = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r138_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r138.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r138 h (by simp [Rubi.Section1_1_2_8.rubi1128r138, List.lookup])
    (fun s => if s = "c" then 0 else if s = "n" ∨ s = "p" then -1 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r138])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r138, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r138] at hΦ

/-- 1.1.2.8 #140 fails over `ℝ` at `d = 0`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r140_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r140.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r140 h (by simp [Rubi.Section1_1_2_8.rubi1128r140, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r140])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r140, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r140] at hΦ

/-- 1.1.2.8 #149 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r149_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r149.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_8.rubi1128r149 h (by simp [Rubi.Section1_1_2_8.rubi1128r149, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r149])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r149, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r149] at hΦ

/-- 1.1.2.8 #154 fails over `ℝ` at `d = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r154_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r154.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r154 h (by simp [Rubi.Section1_1_2_8.rubi1128r154, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r154])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r154, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r154] at hΦ

/-- 1.1.2.8 #163 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r163_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r163.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r163 h (by simp [Rubi.Section1_1_2_8.rubi1128r163, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r163])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r163, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r163] at hΦ

/-- 1.1.2.8 #184 fails over `ℝ` at `a = 0` and `c = 0`, `n = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r184_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r184.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r184 h (by simp [Rubi.Section1_1_2_8.rubi1128r184, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "n" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r184])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r184, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r184] at hΦ

/-- 1.1.2.8 #186 fails over `ℝ` at `b = 0` and `c = 0`, `m = -3`, `n = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r186_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r186.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r186 h (by simp [Rubi.Section1_1_2_8.rubi1128r186, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then -3 else if s = "n" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r186])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r186, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r186] at hΦ

/-- 1.2.1.3 #31 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r31_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1213r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1213r31 h (by simp [Rubi.Section1_1_2_9.rubi1213r31, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1213r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1213r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1213r31] at hΦ

/-- 1.1.2.9 #40 fails over `ℝ` at `a = 0` and `d = 0`, `m = -1`, `p = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1129r40_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r40.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_1_2_9.rubi1129r40 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" ∨ s = "p" then -1 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r40])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r40, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r40] at hΦ

/-- 1.1.2.9 #118 fails over `ℝ` at `f = 0`, `m = -1`, `p = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r118_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r118.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r118 h (by simp [Rubi.Section1_1_2_9.rubi1129r118, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" ∨ s = "p" then -1 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r118])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r118, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r118] at hΦ

/-- 1.1.2.9 #126 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r126_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r126.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r126 h (by simp [Rubi.Section1_1_2_9.rubi1129r126, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r126])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r126, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r126] at hΦ

/-- 1.1.2.9 #153 fails over `ℝ` at `e = 0`, `n = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r153_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r153.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r153 h (by simp [Rubi.Section1_1_2_9.rubi1129r153, List.lookup])
    (fun s => if s = "e" then 0 else if s = "n" then 3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r153])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r153, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r153] at hΦ

/-- 1.1.2.9 #161 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r161_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r161.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r161 h (by simp [Rubi.Section1_1_2_9.rubi1129r161, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r161])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r161, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r161] at hΦ

/-- 1.1.2.9 #164 fails over `ℝ` at `g = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r164_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r164.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r164 h (by simp [Rubi.Section1_1_2_9.rubi1129r164, List.lookup])
    (fun s => if s = "g" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r164])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r164, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r164] at hΦ

/-- 1.1.2.9 #168 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r168_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r168.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_1_2_9.rubi1129r168 h (by simp [Rubi.Section1_1_2_9.rubi1129r168, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r168])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r168, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r168] at hΦ

/-- 1.1.2.9 #170 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r170_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r170.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r170 h (by simp [Rubi.Section1_1_2_9.rubi1129r170, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r170])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r170, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r170] at hΦ

/-- 1.1.2.9 #173 fails over `ℝ` at `a = 0` and `d = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r173_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r173.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r173 h (by simp [Rubi.Section1_1_2_9.rubi1129r173, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r173])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r173, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r173] at hΦ

/-- 1.1.3.1 #4 fails over `ℝ` at `a = 0`, `p = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1131r4_counterexample_holdsF_real : ¬Rubi.Section1_1_3_1.rubi1131r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_1.rubi1131r4 h (by simp [Rubi.Section1_1_3_1.rubi1131r4, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_3_1.rubi1131r4])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_1.rubi1131r4, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_1.rubi1131r4] at hΦ

/-- 1.1.3.2 #14 fails over `ℝ` at `a1 = 0` and `a2 = 0`, `n = -1`, `p = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1132r14_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_2.rubi1132r14 h (by simp [Rubi.Section1_1_3_2.rubi1132r14, List.lookup])
    (fun s => if s = "a1" then 0 else if s = "a2" then 0 else if s = "n" then -1 else if s = "p"
      then -2 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.rubi1132r14] at hΦ

/-- 1.1.3.2 #16 fails over `ℝ` at `a1 = 0` and `a2 = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1132r16_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_2.rubi1132r16 h (by simp [Rubi.Section1_1_3_2.rubi1132r16, List.lookup])
    (fun s => if s = "a1" then 0 else if s = "a2" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.rubi1132r16] at hΦ

/-- 1.1.3.2 #77 fails over `ℝ` at `a1 = 0` and `a2 = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1132r77_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r77.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_2.rubi1132r77 h (by simp [Rubi.Section1_1_3_2.rubi1132r77, List.lookup])
    (fun s => if s = "a1" then 0 else if s = "a2" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r77])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r77, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_2.rubi1132r77] at hΦ

/-- 1.1.3.4 #18 fails over `ℝ` at `a = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1134r18_counterexample_holdsF_real : ¬Rubi.Section1_1_3_4.rubi1134r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_4.rubi1134r18 h (by simp [Rubi.Section1_1_3_4.rubi1134r18, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_3_4.rubi1134r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_4.rubi1134r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_3_4.rubi1134r18] at hΦ

/-- 1.2.1.1 #22 fails over `ℝ` at `b = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1211c22_counterexample_holdsF_real : ¬Rubi.Section1_2_1_1.r1211c22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_1.r1211c22 h (by simp [Rubi.Section1_2_1_1.r1211c22, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_1.r1211c22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_1.r1211c22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_1.r1211c22] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesB
