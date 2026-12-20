module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_2_3
public import OSR.Rubi.Stated.Section1_1_2_4
public import OSR.Rubi.Stated.Section1_1_2_5
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section1_2_2_7
public import OSR.Rubi.Stated.Section1_2_3_3
public import OSR.Rubi.Stated.Section1_2_3_4

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, more rules, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesD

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

/-- 1.1.2.4 #26 fails over `ℝ` at `b = 0` and `d = 0`, `m = 4`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1124r26_counterexample_holdsF_real : ¬Rubi.Section1_1_2_4.rubi1124r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_4.rubi1124r26 h (by simp [Rubi.Section1_1_2_4.rubi1124r26, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then 4 else if s = "p" then
      -2 else 1)
    (by real_defined [Rubi.Section1_1_2_4.rubi1124r26])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_4.rubi1124r26, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_4.rubi1124r26] at hΦ

/-- 1.2.1.2 #60 fails over `ℝ` at `a = 0` and `d = 0`, `m = -3`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1212c60_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c60 h (by simp [Rubi.Section1_2_1_2.r1212c60, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -3 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c60])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c60, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_2.r1212c60] at hΦ

/-- rubi1214r30Old fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r30Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4.rubi1214r30Old.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4.rubi1214r30Old h (by simp [Rubi.Section1_2_1_4.rubi1214r30Old, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1214r30Old])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1214r30Old, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_4.rubi1214r30Old] at hΦ

/-- 1.2.1.5 #57 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1215r57_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1215r57.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_5.rubi1215r57 h (by simp [Rubi.Section1_2_1_5.rubi1215r57, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1215r57])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1215r57, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_5.rubi1215r57] at hΦ

/-- 1.2.2.3 #98 fails over `ℝ` at `d = 0`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c98_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c98.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c98 h (by simp [Rubi.Section1_2_2_3.r1223c98, List.lookup])
    (fun s => if s = "d" then 0 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c98])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c98, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c98] at hΦ

/-- 1.1.1.3 #25 fails over `ℝ` at `m = -2`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c25_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c25.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_1_1_3.r1113c25 h
    (fun s => if s = "m" ∨ s = "n" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c25])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c25, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c25] at hΦ

/-- 1.1.1.3 #12 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r12_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.rubi1113r12 h (by simp [Rubi.Section1_1_1_3.rubi1113r12, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r12, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.rubi1113r12] at hΦ

/-- 1.1.2.7 #68 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r68_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r68.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r68 h (by simp [Rubi.Section1_1_2_7.rubi1127r68, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r68])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r68, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_7.rubi1127r68] at hΦ

/-- 1.1.2.8 #150 fails over `ℝ` at `A = 0` and `d = 0`, `a = -1`, `b = 4`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r150_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r150.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r150 h (by simp [Rubi.Section1_1_2_8.rubi1128r150, List.lookup])
    (fun s => if s = "A" then 0 else if s = "d" then 0 else if s = "a" then -1 else if s = "b" then
      4 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r150])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r150, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_8.rubi1128r150] at hΦ

/-- 1.2.2.3 #101 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c101_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c101.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c101 h (by simp [Rubi.Section1_2_2_3.r1223c101, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c101])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c101, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c101] at hΦ

/-- 1.2.2.4 #81 fails over `ℝ` at `a = 0`, `m = 4`, `p = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c81_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c81.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c81 h (by simp [Rubi.Section1_2_2_4.r1224c81, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 4 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c81])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c81, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c81] at hΦ

/-- 1.2.3.3 #67 fails over `ℝ` at `a = -3`, `c = -3`, `d = -3`, `e = -3`, `n = 2`, `n2 = 4`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi1233r67_counterexample_holdsF_real : ¬Rubi.Section1_2_3_3.rubi1233r67.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_3_3.rubi1233r67 h (by simp [Rubi.Section1_2_3_3.rubi1233r67, List.lookup])
    (fun s => if s = "a" ∨ s = "c" ∨ s = "d" ∨ s = "e" then -3 else if s = "n" then 2 else if s =
      "n2" then 4 else 1)
    (by real_defined [Rubi.Section1_2_3_3.rubi1233r67])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_3.rubi1233r67, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_3_3.rubi1233r67] at hΦ

/-- 1.1.3.3 #48 fails over `ℝ` at `a = 0`, `c = 5`, `d = -1`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1133r48_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1133r48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_3.rubi1133r48 h (by simp [Rubi.Section1_1_2_3.rubi1133r48, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 5 else if s = "d" then -1 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1133r48])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1133r48, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_3.rubi1133r48] at hΦ

/-- 1.2.1.3 #40 fails over `ℝ` at `e = 0` and `f = 0` and `g = 0`, `m = -1`, `p = -1`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1213r40_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r40.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_3List.rubi1213r40 h
    (fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "g" then 0 else if s = "m" ∨ s =
      "p" then -1 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r40])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r40, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r40] at hΦ

/-- 1.2.1.4 #68 fails over `ℝ` at `e = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r68_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r68.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r68 h (by simp [Rubi.Section1_2_1_4List.rubi1214r68,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r68])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r68, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_4List.rubi1214r68] at hΦ

/-- 1.2.2.4 #82 fails over `ℝ` at `c = 0` and `e = 0`, `m = 4`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c82_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c82.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c82 h (by simp [Rubi.Section1_2_2_4.r1224c82, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 4 else if s = "p" then
      -2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c82])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c82, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_2_4.r1224c82] at hΦ

/-- 1.2.2.4 #94 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r94_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r94.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r94 h (by simp [Rubi.Section1_2_2_4.rubi1224r94, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r94])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r94, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_4.rubi1224r94] at hΦ

/-- 1.1.1.3 #13 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c13_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c13 h (by simp [Rubi.Section1_1_1_3.r1113c13, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c13])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c13, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.r1113c13] at hΦ

/-- 1.1.3.3 #49 fails over `ℝ` at `c = -1`, `d = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1133r49_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1133r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_3.rubi1133r49 h (by simp [Rubi.Section1_1_2_3.rubi1133r49, List.lookup])
    (fun s => if s = "c" then -1 else if s = "d" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1133r49])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1133r49, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_3.rubi1133r49] at hΦ

/-- 1.1.3.5 #36 fails over `ℝ` at `a = 0` and `b = 0` and `f = 0`, `c = -1`, `d = 4`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1135r36_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_5.rubi1135r36 h (by simp [Rubi.Section1_1_2_5.rubi1135r36, List.lookup])
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "f" then 0 else if s = "c" then
      -1 else if s = "d" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r36])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r36, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_5.rubi1135r36] at hΦ

/-- 1.1.2.7 #71 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r71_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r71.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r71 h (by simp [Rubi.Section1_1_2_7.rubi1127r71, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r71])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r71, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_7.rubi1127r71] at hΦ

/-- 1.1.2.9 #167 fails over `ℝ` at `a = -1`, `b = 4`, `e = 2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r167_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r167.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r167 h (by simp [Rubi.Section1_1_2_9.rubi1129r167, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else if s = "e" then 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r167])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r167, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_9.rubi1129r167] at hΦ

/-- 1.1.3.3 #30 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1133r30_counterexample_holdsF_real : ¬Rubi.Section1_1_3_3.rubi1133r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_3.rubi1133r30 h (by simp [Rubi.Section1_1_3_3.rubi1133r30, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_3.rubi1133r30])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_3.rubi1133r30, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_3_3.rubi1133r30] at hΦ

/-- 1.2.1.2 #18 fails over `ℝ` at `d = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c18_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_1_2.r1212c18 h (by simp [Rubi.Section1_2_1_2.r1212c18, List.lookup])
    (fun s => if s = "d" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c18])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c18, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_2.r1212c18] at hΦ

/-- 1.2.1.3 #41 fails over `ℝ` at `c = 0` and `d = 0` and `g = 0`, `m = -1`, `p = -1`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1213r41_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r41.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_3List.rubi1213r41 h
    (fun s => if s = "c" then 0 else if s = "d" then 0 else if s = "g" then 0 else if s = "m" ∨ s =
      "p" then -1 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r41])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r41, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r41] at hΦ

/-- 1.2.2.3 #64 fails over `ℝ` at `e = 0`, `b = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c64_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c64.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c64 h (by simp [Rubi.Section1_2_2_3.r1223c64, List.lookup])
    (fun s => if s = "e" then 0 else if s = "b" then 5 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c64])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c64, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c64] at hΦ

/-- 1.2.2.3 #72 fails over `ℝ` at `e = 0`, `a = -1`, `b = 5`, `c = -1`, `p = 3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem r1223c72_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c72.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c72 h (by simp [Rubi.Section1_2_2_3.r1223c72, List.lookup])
    (fun s => if s = "e" then 0 else if s = "a" ∨ s = "c" then -1 else if s = "b" then 5 else if s =
      "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c72])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c72, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c72] at hΦ

/-- 1.2.2.4 #63 fails over `ℝ` at `d = 0`, `b = 5`, `c = -1`, `m = 2`, `p = 3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem r1224c63_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c63 h (by simp [Rubi.Section1_2_2_4.r1224c63, List.lookup])
    (fun s => if s = "d" then 0 else if s = "b" then 5 else if s = "c" then -1 else if s = "m" then
      2 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c63])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c63, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_4.r1224c63] at hΦ

/-- 1.2.2.4 #95 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r95_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r95.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r95 h (by simp [Rubi.Section1_2_2_4.rubi1224r95, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r95])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r95, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_4.rubi1224r95] at hΦ

/-- 1.2.2.7 #21 fails over `ℝ` at `A = 0` and `e = 0`, `b = 5`, `c = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1227c21_counterexample_holdsF_real : ¬Rubi.Section1_2_2_7.r1227c21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_7.r1227c21 h (by simp [Rubi.Section1_2_2_7.r1227c21, List.lookup])
    (fun s => if s = "A" then 0 else if s = "e" then 0 else if s = "b" then 5 else if s = "c" then
      -1 else 1)
    (by real_defined [Rubi.Section1_2_2_7.r1227c21])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_7.r1227c21, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_7.r1227c21] at hΦ

/-- 1.1.1.3 #22 fails over `ℝ` at `m = -2`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r22_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r22.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_1_1_3.rubi1113r22 h
    (fun s => if s = "m" ∨ s = "n" then -2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r22, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_1_3.rubi1113r22] at hΦ

/-- 1.1.2.7 #23 fails over `ℝ` at `b = 0` and `d = 0`, `n = -2`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1127r23_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r23 h (by simp [Rubi.Section1_1_2_7.rubi1127r23, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "n" then -2 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r23])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r23, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_7.rubi1127r23] at hΦ

/-- 1.1.2.8 #116 fails over `ℝ` at `b = 0` and `d = 0`, `m = -3`, `n = -2`, `p = 1 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1128r116_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r116.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r116 h (by simp [Rubi.Section1_1_2_8.rubi1128r116, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -3 else if s = "n" then
      -2 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r116])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r116, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r116] at hΦ

/-- 1.2.1.4 #88 fails over `ℝ` at `a = 0` and `c = 0`, `f = 3`, `m = 5`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r88_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r88.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r88 h (by simp [Rubi.Section1_2_1_4List.rubi1214r88,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "f" then 3 else if s = "m" then 5
      else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r88])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r88, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r88] at hΦ

/-- 1.2.2.3 #66 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c66_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c66 h (by simp [Rubi.Section1_2_2_3.r1223c66, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c66])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c66, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c66] at hΦ

/-- 1.2.2.3 #75 fails over `ℝ` at `e = 0`, `b = 5`, `c = -1`, `p = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1223c75_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c75.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c75 h (by simp [Rubi.Section1_2_2_3.r1223c75, List.lookup])
    (fun s => if s = "e" then 0 else if s = "b" then 5 else if s = "c" then -1 else if s = "p" then
      3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c75])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c75, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c75] at hΦ

/-- 1.2.2.3 #94 fails over `ℝ` at `d = 0`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c94_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c94.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c94 h (by simp [Rubi.Section1_2_2_3.r1223c94, List.lookup])
    (fun s => if s = "d" then 0 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c94])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c94, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c94] at hΦ

/-- 1.1.3.5 #20 fails over `ℝ` at `b = 0` and `f = 0`, `c = 4`, `d = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r20_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_5.rubi1135r20 h (by simp [Rubi.Section1_1_2_5.rubi1135r20, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "c" then 4 else if s = "d" then
      -1 else 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r20])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r20, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_5.rubi1135r20] at hΦ

/-- 1.1.2.9 #134 fails over `ℝ` at `a = 0` and `d = 0`, `m = -3`, `n = 4`, `p = -2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1129r134_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r134.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r134 h (by simp [Rubi.Section1_1_2_9.rubi1129r134, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -3 else if s = "n" then
      4 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r134])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r134, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r134] at hΦ

/-- 1.2.1.3 #44 fails over `ℝ` at `m = -1`, `p = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r44_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r44 h (by simp [Rubi.Section1_2_1_3List.rubi1213r44,
      List.lookup])
    (fun s => if s = "m" ∨ s = "p" then -1 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r44])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r44, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r44] at hΦ

/-- 1.2.2.3 #67 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c67_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c67.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c67 h (by simp [Rubi.Section1_2_2_3.r1223c67, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c67])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c67, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c67] at hΦ

/-- 1.2.2.3 #95 fails over `ℝ` at `d = 0`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c95_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c95.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c95 h (by simp [Rubi.Section1_2_2_3.r1223c95, List.lookup])
    (fun s => if s = "d" then 0 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c95])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c95, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c95] at hΦ

/-- 1.2.2.4 #67 fails over `ℝ` at `e = 0`, `b = 4`, `c = -1`, `m = -2`, `p = 1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem r1224c67_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c67.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c67 h (by simp [Rubi.Section1_2_2_4.r1224c67, List.lookup])
    (fun s => if s = "e" then 0 else if s = "b" then 4 else if s = "c" then -1 else if s = "m" then
      -2 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c67])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c67, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_4.r1224c67] at hΦ

/-- 1.2.2.7 #15 fails over `ℝ` at `A = 0` and `e = 0`, `b = 5`, `c = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1227r15_counterexample_holdsF_real : ¬Rubi.Section1_2_2_7.rubi1227r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_7.rubi1227r15 h (by simp [Rubi.Section1_2_2_7.rubi1227r15, List.lookup])
    (fun s => if s = "A" then 0 else if s = "e" then 0 else if s = "b" then 5 else if s = "c" then
      -1 else 1)
    (by real_defined [Rubi.Section1_2_2_7.rubi1227r15])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_7.rubi1227r15, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_7.rubi1227r15] at hΦ

/-- 1.2.3.4 #7 fails over `ℝ` at `n = 0` and `n2 = 0`, `m = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1234r7_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_3_4.rubi1234r7 h (by simp [Rubi.Section1_2_3_4.rubi1234r7, List.lookup])
    (fun s => if s = "n" then 0 else if s = "n2" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r7])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r7, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r7] at hΦ

/-- 1.1.2.8 #126 fails over `ℝ` at `b = 0` and `d = 0`, `m = -2`, `n = -2`, `p = 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1128r126_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r126.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r126 h (by simp [Rubi.Section1_1_2_8.rubi1128r126, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" ∨ s = "n" then -2 else if s =
      "p" then 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r126])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r126, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_8.rubi1128r126] at hΦ

/-- 1.1.2.8 #183 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r183_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r183.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r183 h (by simp [Rubi.Section1_1_2_8.rubi1128r183, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r183])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r183, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_8.rubi1128r183] at hΦ

/-- 1.1.2.9 #136 fails over `ℝ` at `c = 0` and `e = 0`, `m = -1`, `n = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1129r136_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r136.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r136 h (by simp [Rubi.Section1_1_2_9.rubi1129r136, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -1 else if s = "n" then
      -2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r136])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r136, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_1_2_9.rubi1129r136] at hΦ

/-- 1.2.2.3 #68 fails over `ℝ` at `e = 0`, `a = -1`, `b = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c68_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c68.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c68 h (by simp [Rubi.Section1_2_2_3.r1223c68, List.lookup])
    (fun s => if s = "e" then 0 else if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c68])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c68, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c68] at hΦ

/-- 1.2.2.3 #97 fails over `ℝ` at `d = 0`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c97_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c97.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c97 h (by simp [Rubi.Section1_2_2_3.r1223c97, List.lookup])
    (fun s => if s = "d" then 0 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c97])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c97, h0, h0.ne', pow_pos h0 2, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c97] at hΦ

/-- 1.2.3.4 #8 fails over `ℝ` at `d = 0` and `n = 0` and `n2 = 0` and `p = 0`, `m = -1`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1234r8_counterexample_holdsF_real : ¬Rubi.Section1_2_3_4.rubi1234r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section1_2_3_4.rubi1234r8 h (by simp [Rubi.Section1_2_3_4.rubi1234r8, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 0 else if s = "n2" then 0 else if s = "p" then
      0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section1_2_3_4.rubi1234r8])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_3_4.rubi1234r8, h0, h0.ne', pow_pos h0 2])
  real_defined [Rubi.Section1_2_3_4.rubi1234r8] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesD
