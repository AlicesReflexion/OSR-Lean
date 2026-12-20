module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5List
public import OSR.Rubi.Stated.Section1_2_1_7List
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4

@[expose] public section

/-! # RUBI chapter 1: algebraic functions, fractional exponents, part 2, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesF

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

/-- 1.2.1.4 #58 fails over `ℝ` at `c = 0`, `f = 3`, `m = 5 / 2`, `n = 5 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1214r58_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r58.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r58 h (by simp [Rubi.Section1_2_1_4List.rubi1214r58,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 3 else if s = "m" ∨ s = "n" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r58, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r58, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r58, halves, rats] at hΦ

/-- 1.2.1.4 #59 fails over `ℝ` at `a = 0` and `f = 0`, `e = 3`, `m = 5 / 2`, `n = -3 / 2`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi1214r59_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r59.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r59 h (by simp [Rubi.Section1_2_1_4List.rubi1214r59,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "e" then 3 else if s = "m" then 5
      / 2 else if s = "n" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r59, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r59, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r59, halves, rats] at hΦ

/-- 1.2.1.4 #60 fails over `ℝ` at `a = 0` and `f = 0`, `m = 5 / 2`, `n = -3 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1214r60_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r60 h (by simp [Rubi.Section1_2_1_4List.rubi1214r60,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "f" then 0 else if s = "m" then 5 / 2 else if s = "n"
      then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r60, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r60, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r60, halves, rats] at hΦ

/-- 1.2.1.4 #98 fails over `ℝ` at `e = 0`, `n = -3 / 2`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r98_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r98.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r98 h (by simp [Rubi.Section1_2_1_4List.rubi1214r98,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "n" then -3 / 2 else if s = "p" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r98, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r98, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r98, halves, rats] at hΦ

/-- 1.2.1.4 #99 fails over `ℝ` at `e = 0`, `n = -3 / 2`, `p = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r99_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r99.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4List.rubi1214r99 h (by simp [Rubi.Section1_2_1_4List.rubi1214r99,
      List.lookup])
    (fun s => if s = "e" then 0 else if s = "n" then -3 / 2 else if s = "p" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r99, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r99, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r99, halves, rats] at hΦ

/-- 1.2.1.5 #12 fails over `ℝ` at `f = 0`, `b = 3`, `p = 3 / 2`, `q = -1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1215r12_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1215r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_4.rubi1215r12 h (by simp [Rubi.Section1_2_1_4.rubi1215r12, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 3 else if s = "p" then 3 / 2 else if s = "q"
      then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1215r12, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1215r12, h0, h0.ne', pow_pos h0 2, halves, rats,
        pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_4.rubi1215r12, halves, rats] at hΦ

/-- 1.2.1.5 #7 fails over `ℝ` at `a = 0`, `p = -3`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1215r7_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_5List.rubi1215r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_5List.rubi1215r7 h (by simp [Rubi.Section1_2_1_5List.rubi1215r7, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_5List.rubi1215r7, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5List.rubi1215r7, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_5List.rubi1215r7, halves, rats] at hΦ

/-- 1.2.1.7 #9 fails over `ℝ` at `A = 0` and `c = 0`, `p = -3 / 2`, `q = 1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1217r9_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r9 h (by simp [Rubi.Section1_2_1_7List.rubi1217r9, List.lookup])
    (fun s => if s = "A" then 0 else if s = "c" then 0 else if s = "p" then -3 / 2 else if s = "q"
      then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r9, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r9, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r9, halves, rats] at hΦ

/-- 1.2.1.7 #10 fails over `ℝ` at `c = 0`, `p = -3`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r10_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r10 h (by simp [Rubi.Section1_2_1_7List.rubi1217r10,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then -3 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r10, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r10, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r10, halves, rats] at hΦ

/-- 1.2.1.7 #11 fails over `ℝ` at `C = 0` and `a = 0` and `f = 0`, `p = -3`, `q = 1 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1217r11_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r11 h (by simp [Rubi.Section1_2_1_7List.rubi1217r11,
      List.lookup])
    (fun s => if s = "C" then 0 else if s = "a" then 0 else if s = "f" then 0 else if s = "p" then
      -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r11, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r11, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r11, halves, rats] at hΦ

/-- 1.2.1.7 #12 fails over `ℝ` at `a = 0`, `p = -3 / 2`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r12_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r12 h (by simp [Rubi.Section1_2_1_7List.rubi1217r12,
      List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -3 / 2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r12, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r12, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r12, halves, rats] at hΦ

/-- 1.2.1.7 #13 fails over `ℝ` at `A = 0` and `c = 0` and `d = 0`, `p = -2`, `q = 1 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi1217r13_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r13 h (by simp [Rubi.Section1_2_1_7List.rubi1217r13,
      List.lookup])
    (fun s => if s = "A" then 0 else if s = "c" then 0 else if s = "d" then 0 else if s = "p" then
      -2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r13, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r13, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r13, halves, rats] at hΦ

/-- 1.2.1.7 #14 fails over `ℝ` at `C = 0` and `c = 0`, `p = -3`, `q = 5 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1217r14_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r14 h (by simp [Rubi.Section1_2_1_7List.rubi1217r14,
      List.lookup])
    (fun s => if s = "C" then 0 else if s = "c" then 0 else if s = "p" then -3 else if s = "q" then
      5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r14, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r14, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r14, halves, rats] at hΦ

/-- 1.2.1.7 #21 fails over `ℝ` at `A = 0` and `c = 0`, `p = 3 / 2`, `q = 1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x
= 1`. -/
theorem rubi1217r21_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r21 h (by simp [Rubi.Section1_2_1_7List.rubi1217r21,
      List.lookup])
    (fun s => if s = "A" then 0 else if s = "c" then 0 else if s = "p" then 3 / 2 else if s = "q"
      then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r21, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r21, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r21, halves, rats] at hΦ

/-- 1.2.1.7 #22 fails over `ℝ` at `c = 0`, `p = 1 / 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r22_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r22 h (by simp [Rubi.Section1_2_1_7List.rubi1217r22,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 1 / 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r22, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r22, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r22, halves, rats] at hΦ

/-- 1.2.1.7 #23 fails over `ℝ` at `c = 0`, `p = 1 / 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r23_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r23 h (by simp [Rubi.Section1_2_1_7List.rubi1217r23,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 1 / 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r23, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r23, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r23, halves, rats] at hΦ

/-- 1.2.1.7 #24 fails over `ℝ` at `f = 0`, `p = 3 / 2`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r24_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r24 h (by simp [Rubi.Section1_2_1_7List.rubi1217r24,
      List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then 3 / 2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r24, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r24, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r24, halves, rats] at hΦ

/-- 1.2.1.7 #25 fails over `ℝ` at `c = 0`, `p = 3 / 2`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r25_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r25 h (by simp [Rubi.Section1_2_1_7List.rubi1217r25,
      List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 3 / 2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r25, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r25, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r25, halves, rats] at hΦ

/-- 1.2.1.7 #26 fails over `ℝ` at `f = 0`, `p = 3 / 2`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1217r26_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_7List.rubi1217r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_1_7List.rubi1217r26 h (by simp [Rubi.Section1_2_1_7List.rubi1217r26,
      List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then 3 / 2 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_7List.rubi1217r26, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_7List.rubi1217r26, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_7List.rubi1217r26, halves, rats] at hΦ

/-- 1.2.2.1 #26 fails over `ℝ` at `b = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1221c26_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.r1221c26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_1.r1221c26 h (by simp [Rubi.Section1_2_2_1.r1221c26, List.lookup])
    (fun s => if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_1.r1221c26, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.r1221c26, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_1.r1221c26, halves, rats] at hΦ

/-- 1.2.2.2 #3 fails over `ℝ` at `a = 0` and `b = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1222r3_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.rubi1222r3.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_2_2.rubi1222r3 h
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.rubi1222r3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.rubi1222r3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.rubi1222r3, halves, rats] at hΦ

/-- 1.2.2.2 #3 fails over `ℝ` at `c = 0`, `m = 2`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c3_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c3 h (by simp [Rubi.Section1_2_2_2.r1222c3, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 2 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c3, halves, rats] at hΦ

/-- 1.2.2.2 #4 fails over `ℝ` at `b = 0`, `m = -1`, `p = -1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c4_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c4.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_2_2.r1222c4 h
    (fun s => if s = "b" then 0 else if s = "m" then -1 else if s = "p" then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c4, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c4, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c4, halves, rats] at hΦ

/-- 1.2.2.2 #4 fails over `ℝ` at `a = 0` and `b = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1222r4_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.rubi1222r4.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_2_2.rubi1222r4 h
    (fun s => if s = "a" then 0 else if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.rubi1222r4, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.rubi1222r4, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.rubi1222r4, halves, rats] at hΦ

/-- 1.2.2.2 #5 fails over `ℝ` at `b = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c5_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c5 h (by simp [Rubi.Section1_2_2_2.r1222c5, List.lookup])
    (fun s => if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c5, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c5, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c5, halves, rats] at hΦ

/-- 1.2.2.2 #9 fails over `ℝ` at `c = 0`, `m = 5`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c9_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c9 h (by simp [Rubi.Section1_2_2_2.r1222c9, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 5 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c9, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c9, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c9, halves, rats] at hΦ

/-- 1.2.2.2 #10 fails over `ℝ` at `b = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c10_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c10.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c10 h (by simp [Rubi.Section1_2_2_2.r1222c10, List.lookup])
    (fun s => if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c10, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c10, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c10, halves, rats] at hΦ

/-- 1.2.2.2 #11 fails over `ℝ` at `c = 0`, `p = 5 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c11_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c11 h (by simp [Rubi.Section1_2_2_2.r1222c11, List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c11, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c11, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c11, halves, rats] at hΦ

/-- 1.2.2.2 #12 fails over `ℝ` at `b = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1222c12_counterexample_holdsF_real : ¬Rubi.Section1_2_2_2.r1222c12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_2.r1222c12 h (by simp [Rubi.Section1_2_2_2.r1222c12, List.lookup])
    (fun s => if s = "b" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_2.r1222c12, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_2.r1222c12, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_2.r1222c12, halves, rats] at hΦ

/-- 1.2.2.3 #2 fails over `ℝ` at `c = 0`, `p = -1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r2_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r2.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    Rubi.Section1_2_2_3.rubi1223r2 h
    (fun s => if s = "c" then 0 else if s = "p" then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r2, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r2, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.rubi1223r2, halves, rats] at hΦ

/-- 1.2.2.3 #3 fails over `ℝ` at `c = 0`, `p = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r3_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r3 h (by simp [Rubi.Section1_2_2_3.rubi1223r3, List.lookup])
    (fun s => if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.rubi1223r3, halves, rats] at hΦ

/-- 1.2.2.3 #21 fails over `ℝ` at `a = 0` and `c = 0`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r21_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r21 h (by simp [Rubi.Section1_2_2_3.rubi1223r21, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r21, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r21, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.rubi1223r21, halves, rats] at hΦ

/-- 1.2.2.3 #69 fails over `ℝ` at `q = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r69_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r69 h (by simp [Rubi.Section1_2_2_3.rubi1223r69, List.lookup])
    (fun s => if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r69, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r69, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.rubi1223r69, halves, rats] at hΦ

/-- 1.2.2.3 #70 fails over `ℝ` at `c = 0`, `q = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r70_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r70.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.rubi1223r70 h (by simp [Rubi.Section1_2_2_3.rubi1223r70, List.lookup])
    (fun s => if s = "c" then 0 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r70, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r70, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.rubi1223r70, halves, rats] at hΦ

/-- 1.2.2.3 #90 fails over `ℝ` at `b = 0` and `e = 0`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c90_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c90.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c90 h (by simp [Rubi.Section1_2_2_3.r1223c90, List.lookup])
    (fun s => if s = "b" then 0 else if s = "e" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c90, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c90, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.r1223c90, halves, rats] at hΦ

/-- 1.2.2.3 #91 fails over `ℝ` at `e = 0`, `p = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1223c91_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c91.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c91 h (by simp [Rubi.Section1_2_2_3.r1223c91, List.lookup])
    (fun s => if s = "e" then 0 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c91, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c91, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.r1223c91, halves, rats] at hΦ

/-- 1.2.2.3 #92 fails over `ℝ` at `e = 0`, `a = -1`, `b = 5`, `p = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1223c92_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c92.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_3.r1223c92 h (by simp [Rubi.Section1_2_2_3.r1223c92, List.lookup])
    (fun s => if s = "e" then 0 else if s = "a" then -1 else if s = "b" then 5 else if s = "p" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_3.r1223c92, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.r1223c92, h0, h0.ne', pow_pos h0 2, halves, rats, pow_four
        v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_2_3.r1223c92, halves, rats] at hΦ

/-- 1.2.2.4 #39 fails over `ℝ` at `c = 0`, `m = 4`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r39_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r39.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r39 h (by simp [Rubi.Section1_2_2_4.rubi1224r39, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 4 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r39, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r39, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r39, halves, rats] at hΦ

/-- 1.2.2.4 #40 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1224r40_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r40.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r40 h (by simp [Rubi.Section1_2_2_4.rubi1224r40, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r40, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r40, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r40, halves, rats] at hΦ

/-- 1.2.2.4 #41 fails over `ℝ` at `c = 0`, `m = 5 / 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r41_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r41.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r41 h (by simp [Rubi.Section1_2_2_4.rubi1224r41, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 5 / 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r41, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r41, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r41, halves, rats] at hΦ

/-- 1.2.2.4 #42 fails over `ℝ` at `c = 0`, `m = 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r42_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r42.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r42 h (by simp [Rubi.Section1_2_2_4.rubi1224r42, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r42, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r42, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r42, halves, rats] at hΦ

/-- 1.2.2.4 #43 fails over `ℝ` at `a = 0` and `d = 0`, `m = -1`, `q = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1224r43_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r43.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r43 h (by simp [Rubi.Section1_2_2_4.rubi1224r43, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -1 else if s = "q" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r43, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r43, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r43, halves, rats] at hΦ

/-- 1.2.2.4 #44 fails over `ℝ` at `a = 0`, `m = -3`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r44_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r44.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r44 h (by simp [Rubi.Section1_2_2_4.rubi1224r44, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r44, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r44, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r44, halves, rats] at hΦ

/-- 1.2.2.4 #45 fails over `ℝ` at `c = 0`, `m = 4`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c45_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c45 h (by simp [Rubi.Section1_2_2_4.r1224c45, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 4 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c45, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c45, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c45, halves, rats] at hΦ

/-- 1.2.2.4 #45 fails over `ℝ` at `c = 0`, `m = 4`, `q = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r45_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r45.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r45 h (by simp [Rubi.Section1_2_2_4.rubi1224r45, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 4 else if s = "q" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r45, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r45, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r45, halves, rats] at hΦ

/-- 1.2.2.4 #46 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1224c46_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c46.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c46 h (by simp [Rubi.Section1_2_2_4.r1224c46, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c46, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c46, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c46, halves, rats] at hΦ

/-- 1.2.2.4 #46 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1224r46_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r46.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r46 h (by simp [Rubi.Section1_2_2_4.rubi1224r46, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r46, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r46, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r46, halves, rats] at hΦ

/-- 1.2.2.4 #47 fails over `ℝ` at `c = 0`, `m = 5 / 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c47_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c47.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c47 h (by simp [Rubi.Section1_2_2_4.r1224c47, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 5 / 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c47, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c47, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c47, halves, rats] at hΦ

/-- 1.2.2.4 #48 fails over `ℝ` at `c = 0` and `e = 0`, `m = 3`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi1224r48_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r48 h (by simp [Rubi.Section1_2_2_4.rubi1224r48, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 3 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r48, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r48, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r48, halves, rats] at hΦ

/-- 1.2.2.4 #48 fails over `ℝ` at `c = 0`, `m = 2`, `q = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c48_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c48.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c48 h (by simp [Rubi.Section1_2_2_4.r1224c48, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 2 else if s = "q" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c48, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c48, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c48, halves, rats] at hΦ

/-- 1.2.2.4 #49 fails over `ℝ` at `c = 0`, `q = -3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r49_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r49 h (by simp [Rubi.Section1_2_2_4.rubi1224r49, List.lookup])
    (fun s => if s = "c" then 0 else if s = "q" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r49, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r49, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r49, halves, rats] at hΦ

/-- 1.2.2.4 #49 fails over `ℝ` at `a = 0` and `d = 0`, `m = -1`, `q = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1224c49_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c49 h (by simp [Rubi.Section1_2_2_4.r1224c49, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -1 else if s = "q" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c49, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c49, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c49, halves, rats] at hΦ

/-- 1.2.2.4 #50 fails over `ℝ` at `c = 0` and `e = 0`, `q = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1224r50_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.rubi1224r50.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.rubi1224r50 h (by simp [Rubi.Section1_2_2_4.rubi1224r50, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "q" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.rubi1224r50, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.rubi1224r50, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.rubi1224r50, halves, rats] at hΦ

/-- 1.2.2.4 #50 fails over `ℝ` at `a = 0`, `m = -3`, `q = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c50_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c50.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c50 h (by simp [Rubi.Section1_2_2_4.r1224c50, List.lookup])
    (fun s => if s = "a" then 0 else if s = "m" then -3 else if s = "q" then 1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c50, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c50, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c50, halves, rats] at hΦ

/-- 1.2.2.4 #51 fails over `ℝ` at `c = 0`, `m = 4`, `q = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c51_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c51.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c51 h (by simp [Rubi.Section1_2_2_4.r1224c51, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then 4 else if s = "q" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c51, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c51, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c51, halves, rats] at hΦ

/-- 1.2.2.4 #52 fails over `ℝ` at `c = 0` and `e = 0`, `m = 5`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1224c52_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c52.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c52 h (by simp [Rubi.Section1_2_2_4.r1224c52, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 5 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c52, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c52, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c52, halves, rats] at hΦ

/-- 1.2.2.4 #54 fails over `ℝ` at `c = 0` and `e = 0`, `m = 3`, `q = -3 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem r1224c54_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c54.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c54 h (by simp [Rubi.Section1_2_2_4.r1224c54, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then 3 else if s = "q" then
      -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c54, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c54, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c54, halves, rats] at hΦ

/-- 1.2.2.4 #69 fails over `ℝ` at `d = 0`, `m = 2`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c69_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c69.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c69 h (by simp [Rubi.Section1_2_2_4.r1224c69, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then 2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c69, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c69, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c69, halves, rats] at hΦ

/-- 1.2.2.4 #70 fails over `ℝ` at `e = 0`, `m = 4`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c70_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c70.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c70 h (by simp [Rubi.Section1_2_2_4.r1224c70, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then 4 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c70, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c70, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c70, halves, rats] at hΦ

/-- 1.2.2.4 #73 fails over `ℝ` at `d = 0`, `m = -2`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c73_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c73.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c73 h (by simp [Rubi.Section1_2_2_4.r1224c73, List.lookup])
    (fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c73, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c73, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c73, halves, rats] at hΦ

/-- 1.2.2.4 #74 fails over `ℝ` at `e = 0`, `m = -2`, `p = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1224c74_counterexample_holdsF_real : ¬Rubi.Section1_2_2_4.r1224c74.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section1_2_2_4.r1224c74 h (by simp [Rubi.Section1_2_2_4.r1224c74, List.lookup])
    (fun s => if s = "e" then 0 else if s = "m" then -2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_4.r1224c74, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_4.r1224c74, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_4.r1224c74, halves, rats] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesF
