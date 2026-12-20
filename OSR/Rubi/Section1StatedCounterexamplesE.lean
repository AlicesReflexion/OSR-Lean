module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_4_1
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4List

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, fractional exponents, part 1, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesE

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

private theorem not_int (k x : ℤ) (h : k % 2 = 1) : ¬(k / 2 : ℝ) = x := by
  intro h'
  have : k = 2 * x := by exact_mod_cast (by linarith : (k : ℝ) = 2 * x)
  omega

private theorem halves (x : ℤ) : ¬Interp.real.toInt? (1 / 2) = some x ∧
    ¬Interp.real.toInt? (3 / 2) = some x ∧
    ¬Interp.real.toInt? (5 / 2) = some x ∧
    ¬Interp.real.toInt? (7 / 2) = some x ∧
    ¬Interp.real.toInt? (-(1 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(3 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(5 / 2)) = some x ∧
    ¬Interp.real.toInt? (-(7 / 2)) = some x := by
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := not_int 1 x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int 3 x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int 5 x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int 7 x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int (-1) x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int (-3) x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int (-5) x rfl
    norm_num at h ⊢
    exact h
  · have h := not_int (-7) x rfl
    norm_num at h ⊢
    exact h

private theorem rats : (∃ q : ℚ, (1 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (5 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (7 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (-(1 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(3 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(5 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(7 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (0 : ℝ) = q) ∧
    (∃ q : ℚ, (1 : ℝ) = q) ∧
    (∃ q : ℚ, (2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 : ℝ) = q) ∧
    (∃ q : ℚ, (4 : ℝ) = q) ∧
    (∃ q : ℚ, (5 : ℝ) = q) ∧
    (∃ q : ℚ, (-1 : ℝ) = q) ∧
    (∃ q : ℚ, (-2 : ℝ) = q) ∧
    (∃ q : ℚ, (-3 : ℝ) = q) ∧
    (∃ q : ℚ, (-4 : ℝ) = q) :=
  ⟨⟨1 / 2, by norm_num⟩,
    ⟨3 / 2, by norm_num⟩,
    ⟨5 / 2, by norm_num⟩,
    ⟨7 / 2, by norm_num⟩,
    ⟨-1 / 2, by norm_num⟩,
    ⟨-3 / 2, by norm_num⟩,
    ⟨-5 / 2, by norm_num⟩,
    ⟨-7 / 2, by norm_num⟩,
    ⟨0, by norm_num⟩,
    ⟨1, by norm_num⟩,
    ⟨2, by norm_num⟩,
    ⟨3, by norm_num⟩,
    ⟨4, by norm_num⟩,
    ⟨5, by norm_num⟩,
    ⟨-1, by norm_num⟩,
    ⟨-2, by norm_num⟩,
    ⟨-3, by norm_num⟩,
    ⟨-4, by norm_num⟩⟩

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

/-- 1.1.1.2 #10 fails over `ℝ` at `b = 0` and `c = 0`, `m = -3`, `n = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1112r10_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.rubi1112r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_2.rubi1112r10 h (by simp [Rubi.Section1_1_1_2.rubi1112r10, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then -3 else if s = "n" then
      3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_2.rubi1112r10, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.rubi1112r10, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.rubi1112r10, halves, rats] at hΦ

/-- 1.1.1.2 #19 fails over `ℝ` at `b = 0` and `c = 0`, `m = -3`, `n = 3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1112c19_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.r1112c19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_2.r1112c19 h (by simp [Rubi.Section1_1_1_2.r1112c19, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then -3 else if s = "n" then
      3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_2.r1112c19, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.r1112c19, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.r1112c19, halves, rats] at hΦ

/-- 1.1.1.2 #20 fails over `ℝ` at `b = 0` and `d = 0`, `m = -3`, `n = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1112c20_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.r1112c20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_2.r1112c20 h (by simp [Rubi.Section1_1_1_2.r1112c20, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -3 else if s = "n" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_2.r1112c20, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.r1112c20, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.r1112c20, halves, rats] at hΦ

/-- 1.1.1.3 #15 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r15_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.rubi1113r15 h (by simp [Rubi.Section1_1_1_3.rubi1113r15, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r15, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r15, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_3.rubi1113r15, halves, rats] at hΦ

/-- 1.1.1.3 #16 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c16_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_3.r1113c16 h (by simp [Rubi.Section1_1_1_3.r1113c16, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c16, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c16, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_3.r1113c16, halves, rats] at hΦ

/-- 1.1.2.7 #45 fails over `ℝ` at `b = 0` and `d = 0`, `n = -3`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1127r45_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_7.rubi1127r45 h (by simp [Rubi.Section1_1_2_7.rubi1127r45, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "n" then -3 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r45, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r45, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_7.rubi1127r45, halves, rats] at hΦ

/-- 1.1.2.8 #129 fails over `ℝ` at `a = 0` and `c = 0`, `n = 3`, `p = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r129_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r129.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r129 h (by simp [Rubi.Section1_1_2_8.rubi1128r129, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "n" then 3 else if s = "p" then
      -3 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r129, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r129, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r129, halves, rats] at hΦ

/-- 1.1.2.8 #155 fails over `ℝ` at `d = 0`, `p = -1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r155_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r155.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r155 h (by simp [Rubi.Section1_1_2_8.rubi1128r155, List.lookup])
    (fun s => if s = "d" then 0 else if s = "p" then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r155, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r155, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r155, halves, rats] at hΦ

/-- 1.1.2.8 #157 fails over `ℝ` at `b = 0` and `c = 0`, `m = 1 / 2`, `n = 3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1128r157_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r157.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r157 h (by simp [Rubi.Section1_1_2_8.rubi1128r157, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then 1 / 2 else if s = "n"
      then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r157, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r157, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r157, halves, rats] at hΦ

/-- 1.1.2.8 #158 fails over `ℝ` at `b = 0`, `m = 3 / 2`, `n = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r158_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r158.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r158 h (by simp [Rubi.Section1_1_2_8.rubi1128r158, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" then 3 / 2 else if s = "n" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r158, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r158, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r158, halves, rats] at hΦ

/-- 1.1.2.8 #159 fails over `ℝ` at `b = 0`, `m = 1 / 2`, `n = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r159_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r159.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r159 h (by simp [Rubi.Section1_1_2_8.rubi1128r159, List.lookup])
    (fun s => if s = "b" then 0 else if s = "m" ∨ s = "n" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r159, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r159, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r159, halves, rats] at hΦ

/-- 1.1.2.8 #161 fails over `ℝ` at `a = 0` and `d = 0`, `m = -3 / 2`, `n = 5 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1128r161_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r161.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r161 h (by simp [Rubi.Section1_1_2_8.rubi1128r161, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -3 / 2 else if s = "n"
      then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r161, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r161, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r161, halves, rats] at hΦ

/-- 1.1.2.8 #177 fails over `ℝ` at `c = 0`, `n = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r177_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r177.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r177 h (by simp [Rubi.Section1_1_2_8.rubi1128r177, List.lookup])
    (fun s => if s = "c" then 0 else if s = "n" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r177, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r177, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r177, halves, rats] at hΦ

/-- 1.1.2.8 #185 fails over `ℝ` at `c = 0`, `n = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1128r185_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r185.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r185 h (by simp [Rubi.Section1_1_2_8.rubi1128r185, List.lookup])
    (fun s => if s = "c" then 0 else if s = "n" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r185, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r185, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r185, halves, rats] at hΦ

/-- 1.1.2.9 #97 fails over `ℝ` at `c = 0`, `m = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r97_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r97.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r97 h (by simp [Rubi.Section1_1_2_9.rubi1129r97, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r97, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r97, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r97, halves, rats] at hΦ

/-- 1.1.2.9 #99 fails over `ℝ` at `a = 0` and `d = 0`, `m = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r99_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r99.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r99 h (by simp [Rubi.Section1_1_2_9.rubi1129r99, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r99, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r99, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r99, halves, rats] at hΦ

/-- 1.1.2.9 #102 fails over `ℝ` at `c = 0`, `f = 3`, `m = 5 / 2`, `n = 5 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1129r102_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r102.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r102 h (by simp [Rubi.Section1_1_2_9.rubi1129r102, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 3 else if s = "m" ∨ s = "n" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r102, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r102, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r102, halves, rats] at hΦ

/-- 1.1.2.9 #103 fails over `ℝ` at `c = 0`, `f = 3`, `m = 5 / 2`, `n = 5 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1129r103_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r103.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r103 h (by simp [Rubi.Section1_1_2_9.rubi1129r103, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 3 else if s = "m" ∨ s = "n" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r103, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r103, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r103, halves, rats] at hΦ

/-- 1.1.2.9 #104 fails over `ℝ` at `a = 0` and `f = 0`, `m = 5 / 2`, `n = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1129r104_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r104.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r104 h (by simp [Rubi.Section1_1_2_9.rubi1129r104, List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 5 / 2 else if s = "n"
      then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r104, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r104, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r104, halves, rats] at hΦ

/-- 1.1.2.9 #123 fails over `ℝ` at `a = 0`, `m = 2`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r123_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r123.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r123 h (by simp [Rubi.Section1_1_2_9.rubi1129r123, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r123, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r123, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r123, halves, rats] at hΦ

/-- 1.1.2.9 #137 fails over `ℝ` at `c = 0` and `e = 0` and `n = 0`, `m = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1129r137_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r137.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r137 h (by simp [Rubi.Section1_1_2_9.rubi1129r137, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0 else if s = "m" then
      -1 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r137, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r137, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r137, halves, rats] at hΦ

/-- 1.1.2.9 #139 fails over `ℝ` at `c = 0` and `e = 0` and `g = 0` and `n = 0`, `m = 2`, `p = -2`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi1129r139_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r139.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r139 h (by simp [Rubi.Section1_1_2_9.rubi1129r139, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "g" then 0 else if s = "n" then 0
      else if s = "m" then 2 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r139, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r139, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r139, halves, rats] at hΦ

/-- 1.1.2.9 #156 fails over `ℝ` at `e = 0`, `p = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r156_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r156.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r156 h (by simp [Rubi.Section1_1_2_9.rubi1129r156, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r156, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r156, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r156, halves, rats] at hΦ

/-- 1.1.2.9 #174 fails over `ℝ` at `c = 0`, `n = -3 / 2`, `p = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r174_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r174.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r174 h (by simp [Rubi.Section1_1_2_9.rubi1129r174, List.lookup])
    (fun s => if s = "c" then 0 else if s = "n" then -3 / 2 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r174, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r174, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r174, halves, rats] at hΦ

/-- 1.1.4.1 #1 fails over `ℝ` at `b = 0` and `j = 0`, `p = -1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1141r1_counterexample_holdsF_real : ¬Rubi.Section1_1_4_1.rubi1141r1.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_1_4_1.rubi1141r1 h
    (fun s => if s = "b" then 0 else if s = "j" then 0 else if s = "p" then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_4_1.rubi1141r1, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_4_1.rubi1141r1, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_4_1.rubi1141r1, halves, rats] at hΦ

/-- 1.1.4.1 #2 fails over `ℝ` at `a = 0`, `j = -3 / 2`, `n = -2`, `p = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1141r2_counterexample_holdsF_real : ¬Rubi.Section1_1_4_1.rubi1141r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_4_1.rubi1141r2 h (by simp [Rubi.Section1_1_4_1.rubi1141r2, List.lookup])
    (fun s => if s = "a" then 0 else if s = "j" ∨ s = "p" then -3 / 2 else if s = "n" then -2 else
      1)
    (by real_defined [Rubi.Section1_1_4_1.rubi1141r2, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_4_1.rubi1141r2, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_4_1.rubi1141r2, halves, rats] at hΦ

/-- 1.1.4.1 #3 fails over `ℝ` at `a = 0`, `j = 5`, `n = 4`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1141r3_counterexample_holdsF_real : ¬Rubi.Section1_1_4_1.rubi1141r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_4_1.rubi1141r3 h (by simp [Rubi.Section1_1_4_1.rubi1141r3, List.lookup])
    (fun s => if s = "a" then 0 else if s = "j" then 5 else if s = "n" then 4 else if s = "p" then 5
      / 2 else 1)
    (by real_defined [Rubi.Section1_1_4_1.rubi1141r3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_4_1.rubi1141r3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_4_1.rubi1141r3, halves, rats] at hΦ

/-- 1.1.4.1 #7 fails over `ℝ` at `a = 0`, `j = 1 / 2`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1141r7_counterexample_holdsF_real : ¬Rubi.Section1_1_4_1.rubi1141r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_4_1.rubi1141r7 h (by simp [Rubi.Section1_1_4_1.rubi1141r7, List.lookup])
    (fun s => if s = "a" then 0 else if s = "j" then 1 / 2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_4_1.rubi1141r7, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_4_1.rubi1141r7, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_4_1.rubi1141r7, halves, rats] at hΦ

/-- 1.2.1.2 #13 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c13_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c13 h (by simp [Rubi.Section1_2_1_2.r1212c13, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c13, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c13, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c13, halves, rats] at hΦ

/-- 1.2.1.2 #15 fails over `ℝ` at `b = 0` and `c = 0` and `m = 0`, `p = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1212r15_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r15 h (by simp [Rubi.Section1_2_1_2.rubi1212r15, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "m" then 0 else if s = "p" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r15, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r15, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r15, halves, rats] at hΦ

/-- 1.2.1.2 #15 fails over `ℝ` at `c = 0` and `e = 0`, `m = -1`, `p = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1212c15_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c15 h (by simp [Rubi.Section1_2_1_2.r1212c15, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -1 else if s = "p" then
      -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c15, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c15, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c15, halves, rats] at hΦ

/-- 1.2.1.2 #16 fails over `ℝ` at `b = 0` and `c = 0`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r16_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r16 h (by simp [Rubi.Section1_2_1_2.rubi1212r16, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r16, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r16, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r16, halves, rats] at hΦ

/-- 1.2.1.2 #21 fails over `ℝ` at `c = 0` and `e = 0`, `m = 1 / 2`, `p = -1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1212r21_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r21.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_2.rubi1212r21 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 1 / 2 else if s = "p"
      then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r21, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r21, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r21, halves, rats] at hΦ

/-- 1.2.1.2 #21 fails over `ℝ` at `b = 0` and `c = 0` and `d = 0`, `m = -3`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1212c21_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c21 h (by simp [Rubi.Section1_2_1_2.r1212c21, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "d" then 0 else if s = "m" then
      -3 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c21, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c21, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c21, halves, rats] at hΦ

/-- 1.2.1.2 #23 fails over `ℝ` at `a = 0` and `c = 0` and `e = 0`, `m = -3`, `p = 1 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1212r23_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r23.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_2.rubi1212r23 h
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "m" then
      -3 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r23, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r23, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r23, halves, rats] at hΦ

/-- 1.2.1.2 #24 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1212r24_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r24.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_2.rubi1212r24 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r24, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r24, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r24, halves, rats] at hΦ

/-- 1.2.1.2 #25 fails over `ℝ` at `c = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r25_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r25 h (by simp [Rubi.Section1_2_1_2.rubi1212r25, List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r25, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r25, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r25, halves, rats] at hΦ

/-- 1.2.1.2 #26 fails over `ℝ` at `c = 0` and `e = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r26_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r26 h (by simp [Rubi.Section1_2_1_2.rubi1212r26, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r26, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r26, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r26, halves, rats] at hΦ

/-- 1.2.1.2 #28 fails over `ℝ` at `a = 0` and `d = 0`, `m = -2`, `p = 5 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1212r28_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r28 h (by simp [Rubi.Section1_2_1_2.rubi1212r28, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -2 else if s = "p" then
      5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r28, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r28, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r28, halves, rats] at hΦ

/-- 1.2.1.2 #29 fails over `ℝ` at `c = 0`, `m = 1 / 2`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r29_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r29 h (by simp [Rubi.Section1_2_1_2.rubi1212r29, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 1 / 2 else if s = "p" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r29, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r29, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r29, halves, rats] at hΦ

/-- 1.2.1.2 #30 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5 / 2`, `p = -1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1212r30_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r30 h (by simp [Rubi.Section1_2_1_2.rubi1212r30, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 / 2 else if s = "p"
      then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r30, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r30, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r30, halves, rats] at hΦ

/-- 1.2.1.2 #31 fails over `ℝ` at `c = 0` and `e = 0` and `m = 0`, `p = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1212r31_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r31 h (by simp [Rubi.Section1_2_1_2.rubi1212r31, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 0 else if s = "p" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r31, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r31, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r31, halves, rats] at hΦ

/-- 1.2.1.2 #32 fails over `ℝ` at `c = 0` and `e = 0`, `m = -2`, `p = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1212r32_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r32 h (by simp [Rubi.Section1_2_1_2.rubi1212r32, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -2 else if s = "p" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r32, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r32, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r32, halves, rats] at hΦ

/-- 1.2.1.2 #58 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r58_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r58.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r58 h (by simp [Rubi.Section1_2_1_2.rubi1212r58, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r58, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r58, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r58, halves, rats] at hΦ

/-- 1.2.1.2 #60 fails over `ℝ` at `c = 0` and `e = 0`, `m = -1`, `p = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1212r60_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r60 h (by simp [Rubi.Section1_2_1_2.rubi1212r60, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -1 else if s = "p" then
      -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r60, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r60, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r60, halves, rats] at hΦ

/-- 1.2.1.2 #66 fails over `ℝ` at `b = 0` and `d = 0`, `m = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r66_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r66.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r66 h (by simp [Rubi.Section1_2_1_2.rubi1212r66, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r66, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r66, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r66, halves, rats] at hΦ

/-- 1.2.1.3 #23 fails over `ℝ` at `a = 0` and `d = 0`, `m = -1`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1213r23_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r23 h (by simp [Rubi.Section1_2_1_3List.rubi1213r23,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -1 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r23, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r23, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r23, halves, rats] at hΦ

/-- 1.2.1.3 #56 fails over `ℝ` at `c = 0`, `e = 3 / 2`, `m = 5`, `p = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1213r56_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r56.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r56 h (by simp [Rubi.Section1_2_1_3List.rubi1213r56,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 3 / 2 else if s = "m" then 5 else if s = "p"
      then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r56, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r56, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r56, halves, rats] at hΦ

/-- 1.2.1.3 #57 fails over `ℝ` at `a = 0`, `m = 2`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r57_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r57.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r57 h (by simp [Rubi.Section1_2_1_3List.rubi1213r57,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then 2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r57, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r57, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r57, halves, rats] at hΦ

/-- 1.2.1.3 #62 fails over `ℝ` at `c = 0`, `a = 2`, `m = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r62_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r62.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r62 h (by simp [Rubi.Section1_2_1_3List.rubi1213r62,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "a" then 2 else if s = "m" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r62, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r62, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r62, halves, rats] at hΦ

/-- 1.2.1.3 #63 fails over `ℝ` at `c = 0`, `m = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r63_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r63 h (by simp [Rubi.Section1_2_1_3List.rubi1213r63,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r63, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r63, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r63, halves, rats] at hΦ

/-- 1.2.1.3 #70 fails over `ℝ` at `c = 0`, `b = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1213r70_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_3List.rubi1213r70.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_3List.rubi1213r70 h (by simp [Rubi.Section1_2_1_3List.rubi1213r70,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "b" then 3 else 1)
    (by real_defined [Rubi.Section1_2_1_3List.rubi1213r70, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_3List.rubi1213r70, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_3List.rubi1213r70, halves, rats] at hΦ

/-- 1.2.1.4 #9 fails over `ℝ` at `a = 0` and `d = 0`, `m = -2`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1214r9_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r9 h (by simp [Rubi.Section1_2_1_4List.rubi1214r9, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -2 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r9, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r9, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r9, halves, rats] at hΦ

/-- rubi1214r11Old fails over `ℝ` at `c = 0` and `e = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r11Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r11Old.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r11Old h (by simp [Rubi.Section1_2_1_4List.rubi1214r11Old,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r11Old, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r11Old, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r11Old, halves, rats] at hΦ

/-- 1.2.1.4 #13 fails over `ℝ` at `a = 0` and `d = 0`, `n = -1`, `p = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1214r13_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r13 h (by simp [Rubi.Section1_2_1_4List.rubi1214r13,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then -1 else if s = "p" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r13, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r13, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r13, halves, rats] at hΦ

/-- rubi1214r21Old fails over `ℝ` at `c = 0` and `e = 0` and `n = 0`, `m = -3 / 2`, `p = 3 / 2`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi1214r21Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r21Old.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r21Old h (by simp [Rubi.Section1_2_1_4List.rubi1214r21Old,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0 else if s = "m" then
      -3 / 2 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r21Old, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r21Old, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r21Old, halves, rats] at hΦ

/-- rubi1214r22Old fails over `ℝ` at `c = 0`, `g = 4`, `m = 3 / 2`, `p = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1214r22Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r22Old.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r22Old h (by simp [Rubi.Section1_2_1_4List.rubi1214r22Old,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "g" then 4 else if s = "m" then 3 / 2 else if s = "p"
      then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r22Old, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r22Old, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r22Old, halves, rats] at hΦ

/-- rubi1214r26Old fails over `ℝ` at `c = 0`, `g = 4`, `m = 3 / 2`, `p = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1214r26Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r26Old.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r26Old h (by simp [Rubi.Section1_2_1_4List.rubi1214r26Old,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "g" then 4 else if s = "m" then 3 / 2 else if s = "p"
      then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r26Old, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r26Old, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r26Old, halves, rats] at hΦ

/-- 1.2.1.4 #27 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3 / 2`, `p = 3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1214r27_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r27 h (by simp [Rubi.Section1_2_1_4List.rubi1214r27,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 / 2 else if s = "p"
      then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r27, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r27, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r27, halves, rats] at hΦ

/-- 1.2.1.4 #49 fails over `ℝ` at `e = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r49_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r49 h (by simp [Rubi.Section1_2_1_4List.rubi1214r49,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r49, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r49, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r49, halves, rats] at hΦ

/-- 1.2.1.4 #50 fails over `ℝ` at `e = 0`, `p = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r50_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r50.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r50 h (by simp [Rubi.Section1_2_1_4List.rubi1214r50,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r50, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r50, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r50, halves, rats] at hΦ

/-- 1.2.1.4 #56 fails over `ℝ` at `c = 0`, `f = 3`, `m = 5 / 2`, `n = 5 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1214r56_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r56.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r56 h (by simp [Rubi.Section1_2_1_4List.rubi1214r56,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 3 else if s = "m" ∨ s = "n" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r56, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r56, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r56, halves, rats] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesE
