module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section7_3_6

@[expose] public section

/-! # RUBI section 7.3: `exp (n artanh (a x))`, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks
the condition `a ≠ 0`: at `a = 0` the integrand is defined and the result divides by zero. -/

namespace OSR.Rubi.Section7_3StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

private theorem half_int (k : ℤ) : Interp.real.toInt? (1 / 2) ≠ some k := by
  intro h
  have h1 := (Interp.real.toInt?_eq _ _).1 h
  have h2 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

private theorem int_of {u : ℝ} (k : ℤ) (h : u = k) : ∃ n, Interp.real.toInt? u = some n :=
  ⟨k, (Interp.real.toInt?_eq _ _).2 h⟩

private theorem arctanh_zero : Interp.real.fnDefined .arctanh 0 :=
  show (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 by norm_num

private theorem real_one_pow' (p : ℝ) : PowerExt.real.pow 1 p = 1 := Real.one_rpow p

/-- 7.3.6 #13 fails over `ℝ` at `a = 0` and `d = 0`, with `n = 1/2`, with `1` for every other
  parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r13Expo_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r13Expo.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section7_3_6.rubi733r13Expo h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 1 / 2 else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r13Expo, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r13Expo, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r13Expo] at hΦ

/-- 7.3.6 #14 fails over `ℝ` at `a = 0` and `d = 0`, with `n = 1/2`, `p = -2`, with `1` for every
  other parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r14Expo_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r14Expo.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_3_6.rubi733r14Expo h
    (by simp [Rubi.Section7_3_6.rubi733r14Expo, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 1 / 2 else if s = "p"
      then -2 else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r14Expo, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r14Expo, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r14Expo] at hΦ

/-- 7.3.6 #15 fails over `ℝ` at `a = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r15Expo_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r15Expo.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section7_3_6.rubi733r15Expo h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r15Expo, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r15Expo, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r15Expo] at hΦ

/-- 7.3.6 #22 fails over `ℝ` at `a = 0` and `d = 0`, with `n = 1/2`, with `1` for every other
  parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r22Expo_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r22Expo.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section7_3_6.rubi733r22Expo h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 1 / 2 else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r22Expo, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r22Expo, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r22Expo] at hΦ

/-- 7.3.6 #23 fails over `ℝ` at `a = 0` and `d = 0`, with `n = 1/2`, `p = -2`, with `1` for every
  other parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r23_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_3_6.rubi733r23 h
    (by simp [Rubi.Section7_3_6.rubi733r23, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 1 / 2 else if s = "p"
      then -2 else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r23, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r23, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r23] at hΦ

/-- 7.3.6 #24 fails over `ℝ` at `a = 0` and `d = 0`, with `n = 1/2`, `p = -9 / 8`, with `1` for
  every other parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r24_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r24.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section7_3_6.rubi733r24 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 1 / 2 else if s = "p"
      then -(9 / 8) else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r24, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r24, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r24] at hΦ

/-- 7.3.6 #25 fails over `ℝ` at `a = 0` and `d = 0`, with `n = 1/2`, `p = -2`, with `1` for every
  other parameter: the
integrand is defined near `x = 1`, and the result divides by zero. -/
theorem rubi733r25_counterexample_holdsF_real : ¬Rubi.Section7_3_6.rubi733r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_3_6.rubi733r25 h
    (by simp [Rubi.Section7_3_6.rubi733r25, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 1 / 2 else if s = "p"
      then -2 else 1)
    (by
      have i1 := int_of (u := 2 * (-2)) (-4) (by norm_num)
      real_defined [Rubi.Section7_3_6.rubi733r25, half_int, i1])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_6.rubi733r25, h0, h0.ne', pow_pos h0 2, arctanh_zero,
        real_one_pow'])
  real_defined [Rubi.Section7_3_6.rubi733r25] at hΦ

end OSR.Rubi.Section7_3StatedCounterexamples
