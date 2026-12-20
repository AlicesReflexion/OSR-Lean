module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5
public import OSR.Rubi.Stated.Section1_2_1_7List
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section1_2_3_1
public import OSR.Rubi.Stated.Section1_2_3_2
public import OSR.Rubi.Stated.Section1_2_3_3
public import OSR.Rubi.Stated.Section1_2_3_4
public import OSR.Rubi.Stated.Section1_3_1
public import OSR.Rubi.Stated.Section1_4_1

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, sections 1.2 to 1.4, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesC

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #12 fails over `ℝ` at `b = 0` and `d = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c12_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c12 h (by simp [Rubi.Section1_2_1_2.r1212c12, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c12, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c12] at hΦ

/-- 1.2.1.2 #14 fails over `ℝ` at `b = 0` and `c = 0`, `m = 2`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c14_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c14 h (by simp [Rubi.Section1_2_1_2.r1212c14, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then 2 else if s = "p" then
      -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c14] at hΦ

/-- 1.2.1.2 #32 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c32_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c32 h (by simp [Rubi.Section1_2_1_2.r1212c32, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c32] at hΦ

/-- 1.2.1.2 #34 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c34_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c34.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c34 h (by simp [Rubi.Section1_2_1_2.r1212c34, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c34])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c34, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c34] at hΦ

/-- 1.2.1.2 #37 fails over `ℝ` at `c = 0`, `m = 3`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c37_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c37 h (by simp [Rubi.Section1_2_1_2.r1212c37, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 3 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c37])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c37, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c37] at hΦ

/-- 1.2.1.2 #80 fails over `ℝ` at `c = 0`, `d = 5`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c80_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c80.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.r1212c80 h (by simp [Rubi.Section1_2_1_2.r1212c80, List.lookup])
    (fun s => if s = "c" then 0 else if s = "d" then 5 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c80])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c80, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c80] at hΦ

/-- 1.2.1.2 #87 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c87_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c87.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.r1212c87 h (by simp [Rubi.Section1_2_1_2.r1212c87, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c87])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c87, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c87] at hΦ

/-- 1.2.1.2 #37 fails over `ℝ` at `c = 0` and `e = 0`, `m = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r37_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r37 h (by simp [Rubi.Section1_2_1_2.rubi1212r37, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r37])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r37, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.rubi1212r37] at hΦ

/-- 1.2.1.2 #57 fails over `ℝ` at `b = 0` and `d = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r57_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r57.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r57 h (by simp [Rubi.Section1_2_1_2.rubi1212r57, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r57])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r57, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.rubi1212r57] at hΦ

/-- 1.2.1.2 #91 fails over `ℝ` at `c = 0`, `d = 5`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r91_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r91.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.rubi1212r91 h (by simp [Rubi.Section1_2_1_2.rubi1212r91, List.lookup])
    (fun s => if s = "c" then 0 else if s = "d" then 5 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r91])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r91, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.rubi1212r91] at hΦ

/-- 1.2.1.3 #30 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r30_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r30 h (by simp [Rubi.Section1_2_1_3List.rubi1213r30,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r30] at hΦ

/-- 1.2.1.3 #43 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r43_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r43.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r43 h (by simp [Rubi.Section1_2_1_3List.rubi1213r43,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r43])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r43, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r43] at hΦ

/-- 1.2.1.3 #45 fails over `ℝ` at `f = 0`, `m = -1`, `p = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r45_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r45 h (by simp [Rubi.Section1_2_1_3List.rubi1213r45,
      List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" ∨ s = "p" then -1 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r45])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r45, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r45] at hΦ

/-- 1.2.1.3 #49 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r49_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r49 h (by simp [Rubi.Section1_2_1_3List.rubi1213r49,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r49])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r49, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r49] at hΦ

/-- 1.2.1.3 #71 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r71_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r71.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r71 h (by simp [Rubi.Section1_2_1_3List.rubi1213r71,
      List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r71])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r71, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r71] at hΦ

/-- 1.2.1.3 #81 fails over `ℝ` at `e = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r81_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r81 h (by simp [Rubi.Section1_2_1_3List.rubi1213r81,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r81, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r81] at hΦ

/-- 1.2.1.4 #26 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r26_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1214r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4.rubi1214r26 h (by simp [Rubi.Section1_2_1_4.rubi1214r26, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1214r26])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1214r26, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4.rubi1214r26] at hΦ

/-- rubi1214r31Old fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r31Old_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1214r31Old.HoldsF
  .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4.rubi1214r31Old h (by simp [Rubi.Section1_2_1_4.rubi1214r31Old, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1214r31Old])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1214r31Old, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4.rubi1214r31Old] at hΦ

/-- 1.2.1.4 #72 fails over `ℝ` at `g = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r72_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r72.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r72 h (by simp [Rubi.Section1_2_1_4List.rubi1214r72,
      List.lookup])
    (fun s => if s = "g" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r72])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r72, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r72] at hΦ

/-- 1.2.1.4 #80 fails over `ℝ` at `g = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r80_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r80.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r80 h (by simp [Rubi.Section1_2_1_4List.rubi1214r80,
      List.lookup])
    (fun s => if s = "g" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r80])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r80, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r80] at hΦ

/-- 1.2.1.4 #96 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r96_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r96.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r96 h (by simp [Rubi.Section1_2_1_4List.rubi1214r96,
      List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r96])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r96, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r96] at hΦ

/-- 1.2.1.6 #20 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1216r20_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1216r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_5.rubi1216r20 h (by simp [Rubi.Section1_2_1_5.rubi1216r20, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1216r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1216r20, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_5.rubi1216r20] at hΦ

/-- 1.2.1.5 #55 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1215r55_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1215r55.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_5.rubi1215r55 h (by simp [Rubi.Section1_2_1_5.rubi1215r55, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1215r55])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1215r55, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_5.rubi1215r55] at hΦ

/-- 1.2.1.7 #18 fails over `ℝ` at `c = 0`, `p = -2`, `q = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r18_counterexample_holdsF_real : ¬Rubi.Section1_2_1_7List.rubi1217r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r18 h (by simp [Rubi.Section1_2_1_7List.rubi1217r18,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then -2 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r18] at hΦ

/-- 1.2.2.1 #1 fails over `ℝ` at `b = 0` and `c = 0`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1221r1_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.rubi1221r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_1.rubi1221r1 h (by simp [Rubi.Section1_2_2_1.rubi1221r1, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_1.rubi1221r1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.rubi1221r1, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_1.rubi1221r1] at hΦ

/-- 1.2.2.2 #18 fails over `ℝ` at `c = 0`, `m = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c18_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c18 h (by simp [Rubi.Section1_2_2_2.r1222c18, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 3 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.r1222c18] at hΦ

/-- 1.2.2.2 #23 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c23_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c23 h (by simp [Rubi.Section1_2_2_2.r1222c23, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c23, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.r1222c23] at hΦ

/-- 1.2.2.2 #33 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c33_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c33 h (by simp [Rubi.Section1_2_2_2.r1222c33, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.r1222c33] at hΦ

/-- 1.2.2.2 #9 fails over `ℝ` at `c = 0`, `m = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1222r9_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.rubi1222r9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.rubi1222r9 h (by simp [Rubi.Section1_2_2_2.rubi1222r9, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 3 else 1)
    (by real_defined [Rubi.Section1_2_2_2.rubi1222r9])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.rubi1222r9, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.rubi1222r9] at hΦ

/-- 1.2.2.2 #27 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1222r27_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.rubi1222r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.rubi1222r27 h (by simp [Rubi.Section1_2_2_2.rubi1222r27, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_2.rubi1222r27])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.rubi1222r27, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.rubi1222r27] at hΦ

/-- 1.2.1.2 #19 fails over `ℝ` at `a = 0`, `e = 2`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c19_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c19 h (by simp [Rubi.Section1_2_1_2.r1212c19, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 2 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c19])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c19, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c19] at hΦ

/-- 1.2.1.2 #22 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c22_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.r1212c22 h (by simp [Rubi.Section1_2_1_2.r1212c22, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c22] at hΦ

/-- 1.2.1.2 #33 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c33_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c33 h (by simp [Rubi.Section1_2_1_2.r1212c33, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c33] at hΦ

/-- 1.2.1.2 #65 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c65_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c65.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c65 h (by simp [Rubi.Section1_2_1_2.r1212c65, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c65])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c65, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c65] at hΦ

/-- 1.2.1.2 #86 fails over `ℝ` at `b = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c86_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c86.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.r1212c86 h (by simp [Rubi.Section1_2_1_2.r1212c86, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c86])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c86, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c86] at hΦ

/-- 1.2.1.2 #64 fails over `ℝ` at `a = 0`, `e = 2`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r64_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r64.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r64 h (by simp [Rubi.Section1_2_1_2.rubi1212r64, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 2 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r64])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r64, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.rubi1212r64] at hΦ

/-- 1.2.1.2 #92 fails over `ℝ` at `a = 0`, `m = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r92_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r92.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.rubi1212r92 h (by simp [Rubi.Section1_2_1_2.rubi1212r92, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r92])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r92, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.rubi1212r92] at hΦ

/-- 1.2.1.3 #48 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r48_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r48 h (by simp [Rubi.Section1_2_1_3List.rubi1213r48,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r48])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r48, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r48] at hΦ

/-- 1.2.1.3 #82 fails over `ℝ` at `e = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r82_counterexample_holdsF_real : ¬Rubi.Section1_2_1_3List.rubi1213r82.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r82 h (by simp [Rubi.Section1_2_1_3List.rubi1213r82,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r82])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r82, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r82] at hΦ

/-- 1.2.1.5 #10 fails over `ℝ` at `a = 0`, `p = -3`, `q = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1215r10_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1215r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4.rubi1215r10 h (by simp [Rubi.Section1_2_1_4.rubi1215r10, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" ∨ s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1215r10])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1215r10, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4.rubi1215r10] at hΦ

/-- 1.2.1.4 #25 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r25_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1214r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4.rubi1214r25 h (by simp [Rubi.Section1_2_1_4.rubi1214r25, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1214r25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1214r25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4.rubi1214r25] at hΦ

/-- 1.2.1.4 #69 fails over `ℝ` at `e = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r69_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r69 h (by simp [Rubi.Section1_2_1_4List.rubi1214r69,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r69])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r69, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r69] at hΦ

/-- 1.2.1.4 #73 fails over `ℝ` at `g = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r73_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r73 h (by simp [Rubi.Section1_2_1_4List.rubi1214r73,
      List.lookup])
    (fun s => if s = "g" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r73])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r73, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r73] at hΦ

/-- 1.2.1.4 #81 fails over `ℝ` at `g = 0`, `m = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r81_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r81 h (by simp [Rubi.Section1_2_1_4List.rubi1214r81,
      List.lookup])
    (fun s => if s = "g" then 0 else if s = "m" then 4 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r81, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r81] at hΦ

/-- 1.2.1.4 #89 fails over `ℝ` at `c = 0` and `g = 0`, `m = 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r89_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r89.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r89 h (by simp [Rubi.Section1_2_1_4List.rubi1214r89,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "g" then 0 else if s = "m" then 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r89])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r89, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r89] at hΦ

/-- 1.2.1.4 #97 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r97_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4List.rubi1214r97.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r97 h (by simp [Rubi.Section1_2_1_4List.rubi1214r97,
      List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r97])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r97, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r97] at hΦ

/-- 1.2.1.5 #56 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1215r56_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1215r56.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_5.rubi1215r56 h (by simp [Rubi.Section1_2_1_5.rubi1215r56, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1215r56])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1215r56, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_5.rubi1215r56] at hΦ

/-- 1.2.1.5 #58 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1215r58_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1215r58.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_5.rubi1215r58 h (by simp [Rubi.Section1_2_1_5.rubi1215r58, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1215r58])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1215r58, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_5.rubi1215r58] at hΦ

/-- 1.2.1.7 #17 fails over `ℝ` at `c = 0` and `q = 0`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r17_counterexample_holdsF_real : ¬Rubi.Section1_2_1_7List.rubi1217r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r17 h (by simp [Rubi.Section1_2_1_7List.rubi1217r17,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "q" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r17] at hΦ

/-- 1.2.2.1 #2 fails over `ℝ` at `b = 0` and `c = 0` and `n = 0` and `n2 = 0` and `p = 0`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem r1221c2_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.r1221c2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_1.r1221c2 h (by simp [Rubi.Section1_2_2_1.r1221c2, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "n" then 0 else if s = "n2" then
      0 else if s = "p" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_1.r1221c2])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.r1221c2, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_1.r1221c2] at hΦ

/-- 1.2.2.1 #23 fails over `ℝ` at `c = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1221c23_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.r1221c23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_1.r1221c23 h (by simp [Rubi.Section1_2_2_1.r1221c23, List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_1.r1221c23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.r1221c23, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_1.r1221c23] at hΦ

/-- 1.2.2.2 #24 fails over `ℝ` at `c = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c24_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c24 h (by simp [Rubi.Section1_2_2_2.r1222c24, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.r1222c24] at hΦ

/-- 1.2.2.2 #26 fails over `ℝ` at `b = 0`, `m = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1222r26_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.rubi1222r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.rubi1222r26 h (by simp [Rubi.Section1_2_2_2.rubi1222r26, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then 5 else 1)
    (by real_defined [Rubi.Section1_2_2_2.rubi1222r26])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.rubi1222r26, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.rubi1222r26] at hΦ

/-- 1.2.2.2 #14 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1222r14_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.rubi1222r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.rubi1222r14 h (by simp [Rubi.Section1_2_2_2.rubi1222r14, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.rubi1222r14])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.rubi1222r14, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_2.rubi1222r14] at hΦ

/-- 1.2.2.3 #16 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r16_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r16 h (by simp [Rubi.Section1_2_2_3.rubi1223r16, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r16] at hΦ

/-- 1.2.2.3 #23 fails over `ℝ` at `a = 0`, `b = 3`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r23_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r23 h (by simp [Rubi.Section1_2_2_3.rubi1223r23, List.lookup])
    (fun s => if s = "a" then 0 else if s = "b" then 3 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r23, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r23] at hΦ

/-- 1.2.2.3 #74 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c74_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c74.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c74 h (by simp [Rubi.Section1_2_2_3.r1223c74, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c74])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c74, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.r1223c74] at hΦ

/-- 1.2.2.3 #33 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r33_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r33.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r33 h (by simp [Rubi.Section1_2_2_3.rubi1223r33, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r33])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r33, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r33] at hΦ

/-- 1.2.2.4 #17 fails over `ℝ` at `d = 0`, `m = -2`, `q = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r17_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r17 h (by simp [Rubi.Section1_2_2_4.rubi1224r17, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r17])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r17, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r17] at hΦ

/-- 1.2.2.4 #30 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r30_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r30 h (by simp [Rubi.Section1_2_2_4.rubi1224r30, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r30] at hΦ

/-- 1.2.2.4 #86 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r86_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r86.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r86 h (by simp [Rubi.Section1_2_2_4.rubi1224r86, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r86])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r86, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r86] at hΦ

/-- 1.2.2.4 #89 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r89_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r89.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r89 h (by simp [Rubi.Section1_2_2_4.rubi1224r89, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r89])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r89, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r89] at hΦ

/-- 1.2.2.4 #66 fails over `ℝ` at `d = 0`, `m = -2`, `p = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c66_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c66 h (by simp [Rubi.Section1_2_2_4.r1224c66, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c66])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c66, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c66] at hΦ

/-- 1.2.2.4 #78 fails over `ℝ` at `d = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c78_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c78.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c78 h (by simp [Rubi.Section1_2_2_4.r1224c78, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c78])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c78, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c78] at hΦ

/-- 1.2.3.1 #12 fails over `ℝ` at `b = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1231r12_counterexample_holdsF_real : ¬Rubi.Section1_2_3_1.rubi1231r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_1.rubi1231r12 h (by simp [Rubi.Section1_2_3_1.rubi1231r12, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_1.rubi1231r12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_1.rubi1231r12, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_1.rubi1231r12] at hΦ

/-- 1.2.3.2 #1 fails over `ℝ` at `a = 0` and `n = 0` and `n2 = 0`, `m = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1232r1_counterexample_holdsF_real : ¬Rubi.Section1_2_3_2.rubi1232r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_3_2.rubi1232r1 h (by simp [Rubi.Section1_2_3_2.rubi1232r1, List.lookup])
    (fun s => if s = "a" then 0 else if s = "n" then 0 else if s = "n2" then 0 else if s = "m" then
      -1 else 1)
    (by real_defined [Rubi.Section1_2_3_2.rubi1232r1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_2.rubi1232r1, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_2.rubi1232r1] at hΦ

/-- 1.2.3.2 #35 fails over `ℝ` at `b = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1232r35_counterexample_holdsF_real : ¬Rubi.Section1_2_3_2.rubi1232r35.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_2.rubi1232r35 h (by simp [Rubi.Section1_2_3_2.rubi1232r35, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_2.rubi1232r35])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_2.rubi1232r35, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_2.rubi1232r35] at hΦ

/-- 1.2.3.2 #39 fails over `ℝ` at `b = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1232r39_counterexample_holdsF_real : ¬Rubi.Section1_2_3_2.rubi1232r39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_2.rubi1232r39 h (by simp [Rubi.Section1_2_3_2.rubi1232r39, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_2.rubi1232r39])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_2.rubi1232r39, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_2.rubi1232r39] at hΦ

/-- 1.2.3.3 #30 fails over `ℝ` at `e = 0`, `n2 = 2`, `q = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1233r30_counterexample_holdsF_real : ¬Rubi.Section1_2_3_3.rubi1233r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_3.rubi1233r30 h (by simp [Rubi.Section1_2_3_3.rubi1233r30, List.lookup])
    (fun s => if s = "e" then 0 else if s = "n2" then 2 else if s = "q" then -2 else 1)
    (by real_defined [Rubi.Section1_2_3_3.rubi1233r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_3.rubi1233r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_3.rubi1233r30] at hΦ

/-- 1.2.3.4 #113 fails over `ℝ` at `d = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r113_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r113.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_4.rubi1234r113 h (by simp [Rubi.Section1_2_3_4.rubi1234r113, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r113])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r113, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r113] at hΦ

/-- 1.2.3.4 #82 fails over `ℝ` at `a = 0`, `n2 = 2`, `p = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r82_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r82.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_4.rubi1234r82 h (by simp [Rubi.Section1_2_3_4.rubi1234r82, List.lookup])
    (fun s => if s = "a" then 0 else if s = "n2" then 2 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r82])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r82, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r82] at hΦ

/-- 1.2.2.3 #63 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r63_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r63 h (by simp [Rubi.Section1_2_2_3.rubi1223r63, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r63])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r63, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r63] at hΦ

/-- 1.2.2.3 #24 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r24_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r24 h (by simp [Rubi.Section1_2_2_3.rubi1223r24, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r24] at hΦ

/-- 1.2.2.3 #30 fails over `ℝ` at `e = 0`, `q = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r30_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r30 h (by simp [Rubi.Section1_2_2_3.rubi1223r30, List.lookup])
    (fun s => if s = "e" then 0 else if s = "q" then 5 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r30, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r30] at hΦ

/-- 1.2.2.4 #15 fails over `ℝ` at `c = 0`, `m = 2`, `q = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r15_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r15 h (by simp [Rubi.Section1_2_2_4.rubi1224r15, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 2 else if s = "q" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r15] at hΦ

/-- 1.2.2.4 #18 fails over `ℝ` at `e = 0`, `m = -2`, `q = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r18_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r18 h (by simp [Rubi.Section1_2_2_4.rubi1224r18, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" ∨ s = "q" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r18, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r18] at hΦ

/-- 1.2.2.4 #28 fails over `ℝ` at `a = 0`, `m = 5`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r28_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r28 h (by simp [Rubi.Section1_2_2_4.rubi1224r28, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 5 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r28])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r28, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r28] at hΦ

/-- 1.2.2.4 #87 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r87_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r87.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r87 h (by simp [Rubi.Section1_2_2_4.rubi1224r87, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r87])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r87, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r87] at hΦ

/-- 1.2.2.4 #61 fails over `ℝ` at `d = 0`, `m = 4`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c61_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c61 h (by simp [Rubi.Section1_2_2_4.r1224c61, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then 4 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c61])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c61, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c61] at hΦ

/-- 1.2.2.4 #79 fails over `ℝ` at `e = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c79_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c79.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c79 h (by simp [Rubi.Section1_2_2_4.r1224c79, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c79])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c79, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c79] at hΦ

/-- 1.2.3.2 #36 fails over `ℝ` at `b = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1232r36_counterexample_holdsF_real : ¬Rubi.Section1_2_3_2.rubi1232r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_2.rubi1232r36 h (by simp [Rubi.Section1_2_3_2.rubi1232r36, List.lookup])
    (fun s => if s = "b" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_2.rubi1232r36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_2.rubi1232r36, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_2.rubi1232r36] at hΦ

/-- 1.2.3.2 #24 fails over `ℝ` at `n = 0` and `n2 = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1232r24_counterexample_holdsF_real : ¬Rubi.Section1_2_3_2.rubi1232r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_2.rubi1232r24 h (by simp [Rubi.Section1_2_3_2.rubi1232r24, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_3_2.rubi1232r24])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_2.rubi1232r24, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_2.rubi1232r24] at hΦ

/-- 1.2.3.3 #31 fails over `ℝ` at `e = 0`, `n2 = 2`, `q = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1233r31_counterexample_holdsF_real : ¬Rubi.Section1_2_3_3.rubi1233r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_3.rubi1233r31 h (by simp [Rubi.Section1_2_3_3.rubi1233r31, List.lookup])
    (fun s => if s = "e" then 0 else if s = "n2" then 2 else if s = "q" then -1 else 1)
    (by real_defined [Rubi.Section1_2_3_3.rubi1233r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_3.rubi1233r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_3.rubi1233r31] at hΦ

/-- 1.2.3.4 #114 fails over `ℝ` at `a = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r114_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r114.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_4.rubi1234r114 h (by simp [Rubi.Section1_2_3_4.rubi1234r114, List.lookup])
    (fun s => if s = "a" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r114])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r114, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r114] at hΦ

/-- 1.2.3.4 #119 fails over `ℝ` at `d = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r119_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r119.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_4.rubi1234r119 h (by simp [Rubi.Section1_2_3_4.rubi1234r119, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r119])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r119, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r119] at hΦ

/-- rubi131r4U fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi131r4U_counterexample_holdsF_real : ¬Rubi.Section1_3_1.rubi131r4U.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_3_1.rubi131r4U h (by simp [Rubi.Section1_3_1.rubi131r4U, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_3_1.rubi131r4U])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_3_1.rubi131r4U, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_3_1.rubi131r4U] at hΦ

/-- rubi134r11Norm fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi134r11Norm_counterexample_holdsF_real : ¬Rubi.Section1_4_1.rubi134r11Norm.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_4_1.rubi134r11Norm h (by simp [Rubi.Section1_4_1.rubi134r11Norm, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_4_1.rubi134r11Norm])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_4_1.rubi134r11Norm, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_4_1.rubi134r11Norm] at hΦ

/-- 1.2.2.3 #15 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r15_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r15 h (by simp [Rubi.Section1_2_2_3.rubi1223r15, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r15] at hΦ

/-- 1.2.2.3 #31 fails over `ℝ` at `e = 0`, `q = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r31_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r31 h (by simp [Rubi.Section1_2_2_3.rubi1223r31, List.lookup])
    (fun s => if s = "e" then 0 else if s = "q" then 4 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r31])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r31, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r31] at hΦ

/-- 1.2.2.3 #73 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c73_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c73 h (by simp [Rubi.Section1_2_2_3.r1223c73, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c73])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c73, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.r1223c73] at hΦ

/-- 1.2.2.3 #32 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r32_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r32 h (by simp [Rubi.Section1_2_2_3.rubi1223r32, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r32])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r32, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_3.rubi1223r32] at hΦ

/-- 1.2.2.4 #16 fails over `ℝ` at `e = 0`, `m = 2`, `q = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r16_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r16 h (by simp [Rubi.Section1_2_2_4.rubi1224r16, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then 2 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r16])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r16, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r16] at hΦ

/-- 1.2.2.4 #26 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r26_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r26 h (by simp [Rubi.Section1_2_2_4.rubi1224r26, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r26])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r26, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r26] at hΦ

/-- 1.2.2.4 #29 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r29_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r29 h (by simp [Rubi.Section1_2_2_4.rubi1224r29, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r29])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r29, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r29] at hΦ

/-- 1.2.2.4 #88 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r88_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r88.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r88 h (by simp [Rubi.Section1_2_2_4.rubi1224r88, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r88])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r88, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.rubi1224r88] at hΦ

/-- 1.2.2.4 #62 fails over `ℝ` at `d = 0`, `m = 2`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c62_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c62.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c62 h (by simp [Rubi.Section1_2_2_4.r1224c62, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then 2 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c62])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c62, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c62] at hΦ

/-- 1.2.2.4 #65 fails over `ℝ` at `b = 0` and `d = 0`, `m = -2`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1224c65_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c65.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c65 h (by simp [Rubi.Section1_2_2_4.r1224c65, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -2 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c65])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c65, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c65] at hΦ

/-- 1.2.2.4 #77 fails over `ℝ` at `d = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c77_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c77.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c77 h (by simp [Rubi.Section1_2_2_4.r1224c77, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c77])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c77, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c77] at hΦ

/-- 1.2.2.4 #80 fails over `ℝ` at `e = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c80_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c80.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c80 h (by simp [Rubi.Section1_2_2_4.r1224c80, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c80])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c80, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c80] at hΦ

/-- 1.2.2.4 #83 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c83_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c83.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c83 h (by simp [Rubi.Section1_2_2_4.r1224c83, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c83])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c83, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c83] at hΦ

/-- 1.2.3.3 #68 fails over `ℝ` at `n = 0` and `n2 = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1233r68_counterexample_holdsF_real : ¬Rubi.Section1_2_3_3.rubi1233r68.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_3.rubi1233r68 h (by simp [Rubi.Section1_2_3_3.rubi1233r68, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else 1)
    (by real_defined [Rubi.Section1_2_3_3.rubi1233r68])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_3.rubi1233r68, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_3.rubi1233r68] at hΦ

/-- 1.2.3.4 #81 fails over `ℝ` at `n = 0` and `n2 = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r81_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_4.rubi1234r81 h (by simp [Rubi.Section1_2_3_4.rubi1234r81, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r81, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r81] at hΦ

/-- 1.2.3.4 #120 fails over `ℝ` at `a = 0`, `n2 = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r120_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r120.HoldsF .real :=
  by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_4.rubi1234r120 h (by simp [Rubi.Section1_2_3_4.rubi1234r120, List.lookup])
    (fun s => if s = "a" then 0 else if s = "n2" then 2 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r120])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r120, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r120] at hΦ

/-- 1.3.1 #15 fails over `ℝ` at `d = 0`, `p = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi131r15_counterexample_holdsF_real : ¬Rubi.Section1_3_1.rubi131r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_3_1.rubi131r15 h (by simp [Rubi.Section1_3_1.rubi131r15, List.lookup])
    (fun s => if s = "d" then 0 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section1_3_1.rubi131r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_3_1.rubi131r15, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_3_1.rubi131r15] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesC
