module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_4
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section4_1_11
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_9
public import OSR.Rubi.Stated.Section4_5_1_2

@[expose] public section

/-! # RUBI chapters 1 and 4, more rules, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1_4StatedCounterexamplesMore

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

/-- 1.1.1.2 #7 fails over `ℝ` at `a = 0` and `c = 0`, `m = -7 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1112r7_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.rubi1112r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_2.rubi1112r7 h (by simp [Rubi.Section1_1_1_2.rubi1112r7, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "m" then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_2.rubi1112r7, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.rubi1112r7, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.rubi1112r7, halves, rats] at hΦ

/-- 1.1.1.2 #18 fails over `ℝ` at `b = 0` and `d = 0`, `m = 1 / 2`, `n = 5 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1112r18_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.rubi1112r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_1_2.rubi1112r18 h (by simp [Rubi.Section1_1_1_2.rubi1112r18, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then 1 / 2 else if s = "n"
      then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_1_1_2.rubi1112r18, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.rubi1112r18, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.rubi1112r18, halves, rats] at hΦ

/-- 1.1.2.8 #127 fails over `ℝ` at `b = 0` and `d = 0`, `m = 5 / 2`, `n = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1128r127_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r127.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_8.rubi1128r127 h (by simp [Rubi.Section1_1_2_8.rubi1128r127, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then 5 / 2 else if s = "n"
      then -1 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r127, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r127, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r127, halves, rats] at hΦ

/-- 1.1.2.9 #175 fails over `ℝ` at `a = 0` and `d = 0`, `n = 5 / 2`, `p = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1129r175_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r175.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_2_9.rubi1129r175 h (by simp [Rubi.Section1_1_2_9.rubi1129r175, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 5 / 2 else if s = "p"
      then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r175, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r175, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r175, halves, rats] at hΦ

/-- 1.1.3.4 #19 fails over `ℝ` at `a1 = 0` and `a2 = 0`, `n = -1`, `non2 = -1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1134r19_counterexample_holdsF_real : ¬Rubi.Section1_1_3_4.rubi1134r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_1_3_4.rubi1134r19 h (by simp [Rubi.Section1_1_3_4.rubi1134r19, List.lookup])
    (fun s => if s = "a1" then 0 else if s = "a2" then 0 else if s = "n" then -1 else if s = "non2"
      then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_3_4.rubi1134r19, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_4.rubi1134r19, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_3_4.rubi1134r19, halves, rats] at hΦ

/-- 1.2.1.2 #22 fails over `ℝ` at `c = 0` and `e = 0`, `m = 7 / 2`, `p = -7 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1212r22_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r22.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_2.rubi1212r22 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 7 / 2 else if s = "p"
      then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r22, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r22, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r22, halves, rats] at hΦ

/-- 1.2.1.2 #36 fails over `ℝ` at `c = 0` and `e = 0`, `m = 1 / 2`, `p = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1212c36_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.r1212c36 h (by simp [Rubi.Section1_2_1_2.r1212c36, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 1 / 2 else if s = "p"
      then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c36, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c36, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c36, halves, rats] at hΦ

/-- 1.2.1.2 #39 fails over `ℝ` at `c = 0` and `e = 0`, `m = 1 / 2`, `p = -7 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1212r39_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_2.rubi1212r39 h (by simp [Rubi.Section1_2_1_2.rubi1212r39, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 1 / 2 else if s = "p"
      then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r39, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r39, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r39, halves, rats] at hΦ

/-- 1.2.1.4 #10 fails over `ℝ` at `a = 0` and `d = 0`, `p = -7 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r10_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r10 h (by simp [Rubi.Section1_2_1_4List.rubi1214r10,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "p" then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r10, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r10, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r10, halves, rats] at hΦ

/-- 1.2.1.4 #12 fails over `ℝ` at `c = 0` and `e = 0`, `n = -3`, `p = -7 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1214r12_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r12 h (by simp [Rubi.Section1_2_1_4List.rubi1214r12,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "n" then -3 else if s = "p" then
      -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r12, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r12, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r12, halves, rats] at hΦ

/-- 1.2.1.4 #14 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3 / 2`, `p = 3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1214r14_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r14.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_1_4List.rubi1214r14 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 / 2 else if s = "p"
      then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r14, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r14, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r14, halves, rats] at hΦ

/-- 1.2.1.4 #20 fails over `ℝ` at `c = 0` and `e = 0`, `m = -3 / 2`, `n = 3 / 2`, `p = 3 / 2`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi1214r20_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r20 h (by simp [Rubi.Section1_2_1_4List.rubi1214r20,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -3 / 2 else if s = "n" ∨
      s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r20, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r20, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r20, halves, rats] at hΦ

/-- 1.2.2.4 #47 fails over `ℝ` at `a = 0` and `c = 0` and `e = 0`, `m = 2`, `q = -7 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1224r47_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r47.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r47 h (by simp [Rubi.Section1_2_2_4.rubi1224r47, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 2
      else if s = "q" then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r47, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r47, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r47, halves, rats] at hΦ

/-- 1.2.2.4 #53 fails over `ℝ` at `a = 0` and `c = 0` and `e = 0`, `m = 2`, `q = -7 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem r1224c53_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c53.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c53 h (by simp [Rubi.Section1_2_2_4.r1224c53, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 2
      else if s = "q" then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c53, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c53, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c53, halves, rats] at hΦ

/-- 4.1.2.1 #7 fails over `ℝ` at `f = 0`, `d = -1`, `m = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r7_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r7 h (by simp [Rubi.Section4_1_2_1.rubi4121r7, List.lookup])
    (fun s => if s = "f" then 0 else if s = "d" then -1 else if s = "m" then 3 / 2 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r7, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r7, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_2_1.rubi4121r7, halves, rats] at hΦ

/-- 4.1.2.2 #13 fails over `ℝ` at `f = 0`, `b = -1`, `n = -2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r13_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r13 h (by simp [Rubi.Section4_1_2_2.rubi4122r13, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then -1 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r13, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r13, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_2_2.rubi4122r13, halves, rats] at hΦ

/-- 4.1.9 #11 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi419r11_counterexample_holdsF_real : ¬Rubi.Section4_1_9.rubi419r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_9.rubi419r11 h (by simp [Rubi.Section4_1_9.rubi419r11, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_9.rubi419r11, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_9.rubi419r11, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_9.rubi419r11, halves, rats] at hΦ

/-- 4.1.9 #12 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi419r12_counterexample_holdsF_real : ¬Rubi.Section4_1_9.rubi419r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_9.rubi419r12 h (by simp [Rubi.Section4_1_9.rubi419r12, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_9.rubi419r12, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_9.rubi419r12, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_9.rubi419r12, halves, rats] at hΦ

/-- 4.1.9 #17 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi419r17_counterexample_holdsF_real : ¬Rubi.Section4_1_9.rubi419r17.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_9.rubi419r17 h (by simp [Rubi.Section4_1_9.rubi419r17, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_9.rubi419r17, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_9.rubi419r17, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_9.rubi419r17, halves, rats] at hΦ

/-- 4.1.9 #18 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi419r18_counterexample_holdsF_real : ¬Rubi.Section4_1_9.rubi419r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_9.rubi419r18 h (by simp [Rubi.Section4_1_9.rubi419r18, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_9.rubi419r18, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_9.rubi419r18, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_9.rubi419r18, halves, rats] at hΦ

/-- 4.1.9 #23 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi419r23_counterexample_holdsF_real : ¬Rubi.Section4_1_9.rubi419r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_9.rubi419r23 h (by simp [Rubi.Section4_1_9.rubi419r23, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_9.rubi419r23, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_9.rubi419r23, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_9.rubi419r23, halves, rats] at hΦ

/-- 4.1.9 #24 fails over `ℝ` at `b = 0` and `c = 0` and `e = 0` and `n = 0` and `n2 = 0` and `p =
0`, `m = -2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi419r24_counterexample_holdsF_real : ¬Rubi.Section4_1_9.rubi419r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_9.rubi419r24 h (by simp [Rubi.Section4_1_9.rubi419r24, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "e" then 0 else if s = "n" then 0
      else if s = "n2" then 0 else if s = "p" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_9.rubi419r24, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_9.rubi419r24, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_9.rubi419r24, halves, rats] at hΦ

/-- 4.1.11 #15 fails over `ℝ` at `b = 0` and `d = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4111r15_counterexample_holdsF_real : ¬Rubi.Section4_1_11.rubi4111r15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_11.rubi4111r15 h (by simp [Rubi.Section4_1_11.rubi4111r15, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section4_1_11.rubi4111r15, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_11.rubi4111r15, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_11.rubi4111r15, halves, rats] at hΦ

/-- 4.1.11 #16 fails over `ℝ` at `b = 0` and `d = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4111r16_counterexample_holdsF_real : ¬Rubi.Section4_1_11.rubi4111r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_11.rubi4111r16 h (by simp [Rubi.Section4_1_11.rubi4111r16, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section4_1_11.rubi4111r16, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_11.rubi4111r16, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_11.rubi4111r16, halves, rats] at hΦ

/-- 4.5.1.2 #29 fails over `ℝ` at `f = 0`, `m = -5 / 2`, `n = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r29_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r29 h (by simp [Rubi.Section4_5_1_2.rubi4512r29, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -5 / 2 else if s = "n" then 3 / 2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r29, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r29, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_5_1_2.rubi4512r29, halves, rats] at hΦ

end OSR.Rubi.Section1_4StatedCounterexamplesMore
