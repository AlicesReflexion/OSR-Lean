module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section4_1_1_2
public import OSR.Rubi.Stated.Section4_1_1_3
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_5
public import OSR.Rubi.Stated.Section4_3_1_1
public import OSR.Rubi.Stated.Section4_3_1_2
public import OSR.Rubi.Stated.Section4_5_1_1
public import OSR.Rubi.Stated.Section4_5_1_2

@[expose] public section

/-! # RUBI chapters 2 to 7, more rules, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the result is not defined there. -/

namespace OSR.Rubi.Section2_7StatedCounterexamplesMore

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

/-- 4.1.1.2 #9 fails over `ℝ` at `f = 0`, `m = 3 / 2`, `p = -3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r9_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r9 h (by simp [Rubi.Section4_1_1_2.rubi4112r9, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 3 / 2 else if s = "p" then -3 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r9, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r9, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_1_2.rubi4112r9, halves, rats] at hΦ

/-- 4.1.1.2 #27 fails over `ℝ` at `f = 0`, `b = 2`, `m = -3 / 2`, `p = 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4112r27_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r27 h (by simp [Rubi.Section4_1_1_2.rubi4112r27, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" ∨ s = "p" then 2 else if s = "m" then -3 / 2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r27, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r27, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_1_2.rubi4112r27, halves, rats] at hΦ

/-- 4.1.1.2 #28 fails over `ℝ` at `f = 0`, `a = 3 / 2`, `m = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r28_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_2.rubi4112r28 h (by simp [Rubi.Section4_1_1_2.rubi4112r28, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 / 2 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r28, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r28, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_1_2.rubi4112r28, halves, rats] at hΦ

/-- 4.1.1.3 #7 fails over `ℝ` at `f = 0`, `m = -1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r7_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_3.rubi4113r7 h (by simp [Rubi.Section4_1_1_3.rubi4113r7, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r7, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r7, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_1_3.rubi4113r7, halves, rats] at hΦ

/-- 4.1.1.3 #8 fails over `ℝ` at `f = 0`, `m = 5 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4113r8_counterexample_holdsF_real : ¬Rubi.Section4_1_1_3.rubi4113r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_1_3.rubi4113r8 h (by simp [Rubi.Section4_1_1_3.rubi4113r8, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then 5 / 2 else 1)
    (by real_defined [Rubi.Section4_1_1_3.rubi4113r8, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_3.rubi4113r8, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_1_3.rubi4113r8, halves, rats] at hΦ

/-- 4.1.2.1 #63 fails over `ℝ` at `c = 0` and `f = 0`, `a = 2`, `m = -2`, `n = 1 / 2`, with `1`
for every other parameter: the integrand is defined near `x = 1`, and the result is not defined at
`x = 1`. -/
theorem rubi4121r63_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r63.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_1.rubi4121r63 h (by simp [Rubi.Section4_1_2_1.rubi4121r63, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else if s = "a" then 2 else if s = "m" then
      -2 else if s = "n" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r63, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r63, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_2_1.rubi4121r63, halves, rats] at hΦ

/-- 4.1.2.2 #18 fails over `ℝ` at `f = 0`, `b = -1`, `n = -3`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r18_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r18.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r18 h (by simp [Rubi.Section4_1_2_2.rubi4122r18, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then -1 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r18, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r18, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_2_2.rubi4122r18, halves, rats] at hΦ

/-- 4.1.2.2 #55 fails over `ℝ` at `b = 0` and `f = 0`, `m = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4122r55_counterexample_holdsF_real : ¬Rubi.Section4_1_2_2.rubi4122r55.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_2_2.rubi4122r55 h (by simp [Rubi.Section4_1_2_2.rubi4122r55, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "m" then -3 / 2 else 1)
    (by real_defined [Rubi.Section4_1_2_2.rubi4122r55, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_2.rubi4122r55, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_2_2.rubi4122r55, halves, rats] at hΦ

/-- 4.1.5 #3 fails over `ℝ` at `d = 0`, `n = 4`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi415r3_counterexample_holdsF_real : ¬Rubi.Section4_1_5.rubi415r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_1_5.rubi415r3 h (by simp [Rubi.Section4_1_5.rubi415r3, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_1_5.rubi415r3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_5.rubi415r3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_1_5.rubi415r3, halves, rats] at hΦ

/-- 4.3.1.1 #4 fails over `ℝ` at `d = 0`, `n = 3 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4311r4_counterexample_holdsF_real : ¬Rubi.Section4_3_1_1.rubi4311r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined
    Rubi.Section4_3_1_1.rubi4311r4 h (by simp [Rubi.Section4_3_1_1.rubi4311r4, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then 3 / 2 else 1)
    (by real_defined [Rubi.Section4_3_1_1.rubi4311r4, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_1_1.rubi4311r4, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_3_1_1.rubi4311r4, halves, rats] at hΦ

/-- 4.3.1.2 #29 fails over `ℝ` at `b = 0` and `f = 0`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r4312c29_counterexample_holdsF_real : ¬Rubi.Section4_3_1_2.r4312c29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_3_1_2.r4312c29 h (by simp [Rubi.Section4_3_1_2.r4312c29, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else if s = "m" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_3_1_2.r4312c29, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_3_1_2.r4312c29, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_3_1_2.r4312c29, halves, rats] at hΦ

/-- 4.5.1.1 #3 fails over `ℝ` at `d = 0`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4511r3_counterexample_holdsF_real : ¬Rubi.Section4_5_1_1.rubi4511r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_1.rubi4511r3 h (by simp [Rubi.Section4_5_1_1.rubi4511r3, List.lookup])
    (fun s => if s = "d" then 0 else if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section4_5_1_1.rubi4511r3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_1.rubi4511r3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_5_1_1.rubi4511r3, halves, rats] at hΦ

/-- 4.5.1.2 #30 fails over `ℝ` at `f = 0`, `m = -3`, `n = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r30_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r30 h (by simp [Rubi.Section4_5_1_2.rubi4512r30, List.lookup])
    (fun s => if s = "f" then 0 else if s = "m" then -3 else if s = "n" then 4 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r30, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r30, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_5_1_2.rubi4512r30, halves, rats] at hΦ

/-- 4.5.1.2 #60 fails over `ℝ` at `f = 0`, `a = 3`, `m = -3 / 2`, `n = -1`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi4512r60_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r60.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Rubi.Section4_5_1_2.rubi4512r60 h (by simp [Rubi.Section4_5_1_2.rubi4512r60, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 3 else if s = "m" then -3 / 2 else if s = "n"
      then -1 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r60, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r60, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section4_5_1_2.rubi4512r60, halves, rats] at hΦ

end OSR.Rubi.Section2_7StatedCounterexamplesMore
