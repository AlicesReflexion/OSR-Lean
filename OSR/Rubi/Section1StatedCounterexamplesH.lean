module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_1_4
public import OSR.Rubi.Stated.Section1_1_2_2
public import OSR.Rubi.Stated.Section1_1_2_3
public import OSR.Rubi.Stated.Section1_1_2_5
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_1
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_1_3_7
public import OSR.Rubi.Stated.Section1_1_3_8
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_3

@[expose] public section

/-! # RUBI chapter 1, still more rules, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1`, and the result or the new integrand is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesH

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

/-- If a rule holds, its new integrands are defined at `1` when its integrand is defined near
`1`. -/
private theorem rec_integral_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, DefinedF I P (Function.update env r.x 1) i.2 :=
  fun i hi => ((h env hcs 1 (near_one hF)).1 i hi).self_of_nhds

/-- `rec_integral_defined` for a rule with substitutions. -/
private theorem subst_integral_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivSubstHoldsF I P r.x r.conditions r.body r.result r.integrals r.substs)
    (env : String → ℝ) (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals,
      DefinedF I P (Function.update env r.x (substAtF I P env r.substs r.x i.1 1)) i.2 :=
  fun i hi => ((h env hcs 1 (near_one hF)).1 i hi).2.self_of_nhds

private theorem root_one : Interp.real.root 1 2 = 1 ∧ Interp.real.root 4 2 = 2 := by
  refine ⟨Real.sqrt_one, ?_⟩
  change Real.sqrt 4 = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem thirds (x : ℤ) : ¬Interp.real.toInt? (1 / 3) = some x ∧
    ¬Interp.real.toInt? (2 / 3) = some x ∧ ¬Interp.real.toInt? (1 / 4) = some x ∧
    ¬Interp.real.toInt? (3 / 4) = some x ∧ ¬Interp.real.toInt? (5 / 4) = some x ∧
    ¬Interp.real.toInt? 3⁻¹ = some x ∧ ¬Interp.real.toInt? 4⁻¹ = some x := by
  have key : ∀ k n : ℤ, 0 < n → k % n ≠ 0 → ¬((k : ℝ) / n = x) := by
    intro k n hn hk h
    have h1 : (k : ℝ) = x * n := (div_eq_iff (by exact_mod_cast hn.ne')).1 h
    have h2 : k = x * n := by exact_mod_cast h1
    exact hk (by rw [h2, Int.mul_emod_left])
  simp only [Interp.real, intValue?_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using key 1 3 (by norm_num) (by norm_num)
  · simpa using key 2 3 (by norm_num) (by norm_num)
  · simpa using key 1 4 (by norm_num) (by norm_num)
  · simpa using key 3 4 (by norm_num) (by norm_num)
  · simpa using key 5 4 (by norm_num) (by norm_num)
  · simpa using key 1 3 (by norm_num) (by norm_num)
  · simpa using key 1 4 (by norm_num) (by norm_num)

private theorem defs_more (x : ℝ) : Interp.real.fnDefined .arcsinh x ∧
    (Interp.real.fnDefined .arctanh x ↔ -1 < x ∧ x < 1) ∧
    (Interp.real.fnDefined .arccosh x ↔ 1 ≤ x) :=
  ⟨trivial, Iff.rfl, Iff.rfl⟩

private theorem more_vals : 1 < Fn.csc 1 ∧ Interp.real.fn .arcsinh 0 = 0 ∧
    Interp.real.fn .arctanh 0 = 0 ∧ -1 < (Fn.coth 1)⁻¹ ∧ (Fn.coth 1)⁻¹ < 1 := by
  have h : (Fn.coth 1)⁻¹ = Real.tanh 1 := by rw [Fn.coth, one_div, inv_inv]
  refine ⟨?_, Real.arsinh_zero, Real.artanh_zero, ?_, ?_⟩
  · rw [Fn.csc, one_div]
    exact (one_lt_inv₀ sin_one).2 (Real.sin_lt one_pos)
  · rw [h]
    exact Real.neg_one_lt_tanh 1
  · rw [h]
    exact Real.tanh_lt_one 1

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
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

/-- 1.1.1.2 #6 fails over `ℝ` at `a = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1112r6_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.rubi1112r6.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section1_1_1_2.rubi1112r6 h
    (fun s => if s = "a" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_2.rubi1112r6, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.rubi1112r6, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_2.rubi1112r6, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.1.3 #56 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1113c56_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c56.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_1_3.r1113c56 h
    (by simp [Rubi.Section1_1_1_3.r1113c56, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c56, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c56, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_3.r1113c56, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.1.3 #49 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1113r49_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.rubi1113r49.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_1_3.rubi1113r49 h
    (by simp [Rubi.Section1_1_1_3.rubi1113r49, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [Rubi.Section1_1_1_3.rubi1113r49, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.rubi1113r49, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_3.rubi1113r49, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.1.4 #26 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c26_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_1_4.r1114c26 h
    (by simp [Rubi.Section1_1_1_4.r1114c26, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c26, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c26, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_4.r1114c26, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.1.4 #32 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1114c32_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.r1114c32.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_1_4.r1114c32 h
    (by simp [Rubi.Section1_1_1_4.r1114c32, List.lookup])
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_1_4.r1114c32, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.r1114c32, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_4.r1114c32, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.1.4 #26 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r26_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_1_4.rubi1114r26 h
    (by simp [Rubi.Section1_1_1_4.rubi1114r26, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r26, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r26, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_4.rubi1114r26, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.1.4 #31 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1114r31_counterexample_holdsF_real : ¬Rubi.Section1_1_1_4.rubi1114r31.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_1_4.rubi1114r31 h
    (by simp [Rubi.Section1_1_1_4.rubi1114r31, List.lookup])
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_1_4.rubi1114r31, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_4.rubi1114r31, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_1_4.rubi1114r31, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.2 #40 fails over `ℝ` at `c = 0`, `a = 5 / 2`, `b = -1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1132r40_counterexample_holdsF_real : ¬Rubi.Section1_1_2_2.rubi1132r40.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_2.rubi1132r40 h
    (fun s => if s = "c" then 0 else if s = "a" then 5 / 2 else if s = "b" then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_2.rubi1132r40, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_2.rubi1132r40, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_1_2_2.rubi1132r40, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.3 #22 fails over `ℝ` at `a = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1133r22_counterexample_holdsF_real : ¬Rubi.Section1_1_2_3.rubi1133r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_3.rubi1133r22 h
    (by simp [Rubi.Section1_1_2_3.rubi1133r22, List.lookup])
    (fun s => if s = "a" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_3.rubi1133r22, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_3.rubi1133r22, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_3.rubi1133r22, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.5 #21 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r21_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_5.rubi1135r21 h
    (by simp [Rubi.Section1_1_2_5.rubi1135r21, List.lookup])
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r21, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r21, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_5.rubi1135r21, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.5 #22 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r22_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_5.rubi1135r22 h
    (by simp [Rubi.Section1_1_2_5.rubi1135r22, List.lookup])
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r22, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r22, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_5.rubi1135r22, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.5 #23 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r23_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_5.rubi1135r23 h
    (by simp [Rubi.Section1_1_2_5.rubi1135r23, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r23, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r23, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_5.rubi1135r23, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.5 #37 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r37_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_5.rubi1135r37 h
    (by simp [Rubi.Section1_1_2_5.rubi1135r37, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r37, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r37, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_5.rubi1135r37, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.5 #5 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r5_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_5.rubi1135r5 h
    (by simp [Rubi.Section1_1_2_5.rubi1135r5, List.lookup])
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r5, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r5, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_5.rubi1135r5, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.5 #9 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1135r9_counterexample_holdsF_real : ¬Rubi.Section1_1_2_5.rubi1135r9.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_5.rubi1135r9 h
    (by simp [Rubi.Section1_1_2_5.rubi1135r9, List.lookup])
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_2_5.rubi1135r9, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_5.rubi1135r9, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_5.rubi1135r9, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.7 #22 fails over `ℝ` at `b = 0` and `d = 0`, `n = 3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1127r22_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_7.rubi1127r22 h
    (by simp [Rubi.Section1_1_2_7.rubi1127r22, List.lookup])
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "n" then 3 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r22, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r22, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_7.rubi1127r22, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.8 #83 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1128r83_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r83.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_8.rubi1128r83 h
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r83, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r83, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_8.rubi1128r83, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.8 #84 fails over `ℝ` at `b = 0` and `d = 0`, `m = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1128r84_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r84.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_8.rubi1128r84 h
    (fun s => if s = "b" then 0 else if s = "d" then 0 else if s = "m" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r84, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r84, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_8.rubi1128r84, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.9 #108 fails over `ℝ` at `a = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1129r108_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r108.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_9.rubi1129r108 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r108, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r108, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_9.rubi1129r108, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.9 #109 fails over `ℝ` at `a = 0` and `d = 0`, `n = -1`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1129r109_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r109.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_9.rubi1129r109 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then -1 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r109, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r109, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_9.rubi1129r109, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.9 #163 fails over `ℝ` at `g = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r163_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r163.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_9.rubi1129r163 h
    (by simp [Rubi.Section1_1_2_9.rubi1129r163, List.lookup])
    (fun s => if s = "g" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r163, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r163, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_9.rubi1129r163, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.2.9 #169 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1129r169_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r169.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_2_9.rubi1129r169 h
    (by simp [Rubi.Section1_1_2_9.rubi1129r169, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r169, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r169, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_2_9.rubi1129r169, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.1 #12 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1131r12_counterexample_holdsF_real : ¬Rubi.Section1_1_3_1.rubi1131r12.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_3_1.rubi1131r12 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_1.rubi1131r12, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_1.rubi1131r12, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_1.rubi1131r12, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.1 #24 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1131r24_counterexample_holdsF_real : ¬Rubi.Section1_1_3_1.rubi1131r24.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_3_1.rubi1131r24 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_1.rubi1131r24, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_1.rubi1131r24, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_1.rubi1131r24, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.2 #32 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1132r32_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r32.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_3_2.rubi1132r32 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r32, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r32, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_2.rubi1132r32, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.2 #34 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1132r34_counterexample_holdsF_real : ¬Rubi.Section1_1_3_2.rubi1132r34.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_3_2.rubi1132r34 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_2.rubi1132r34, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_2.rubi1132r34, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_2.rubi1132r34, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.3 #29 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1133r29_counterexample_holdsF_real : ¬Rubi.Section1_1_3_3.rubi1133r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_1_3_3.rubi1133r29 h
    (by simp [Rubi.Section1_1_3_3.rubi1133r29, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_3.rubi1133r29, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_3.rubi1133r29, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_3.rubi1133r29, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.7 #7 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1137r7_counterexample_holdsF_real : ¬Rubi.Section1_1_3_7.rubi1137r7.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_3_7.rubi1137r7 h
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_1_3_7.rubi1137r7, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_7.rubi1137r7, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_7.rubi1137r7, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.1.3.8 #1 fails over `ℝ` at `a = 0` and `e = 0`, `m = -3 / 4`, `q = 1 / 4`, `r = 3 / 4`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi1138r1_counterexample_holdsF_real : ¬Rubi.Section1_1_3_8.rubi1138r1.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section1_1_3_8.rubi1138r1 h
    (fun s => if s = "a" then 0 else if s = "e" then 0 else if s = "m" then -3 / 4 else if s = "q"
      then 1 / 4 else if s = "r" then 3 / 4 else 1)
    (by real_defined [Rubi.Section1_1_3_8.rubi1138r1, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_3_8.rubi1138r1, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_1_3_8.rubi1138r1, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.2 #28 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c28_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c28.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.r1212c28 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c28, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c28, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_2.r1212c28, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.2 #66 fails over `ℝ` at `a = 0` and `b = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1212c66_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c66.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section1_2_1_2.r1212c66 h
    (fun s => if s = "a" then 0 else if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c66, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c66, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_2.r1212c66, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.2 #10 fails over `ℝ` at `a = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1212r10_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r10.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section1_2_1_2.rubi1212r10 h
    (fun s => if s = "a" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r10, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r10, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_2.rubi1212r10, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.2 #119 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1212r119_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_2.rubi1212r119.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.rubi1212r119 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r119, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r119, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_2.rubi1212r119, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.2 #120 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1212r120_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_2.rubi1212r120.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.rubi1212r120 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r120, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r120, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_2.rubi1212r120, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.4 #78 fails over `ℝ` at `g = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r78_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r78.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_1_4List.rubi1214r78 h
    (by simp [Rubi.Section1_2_1_4List.rubi1214r78, List.lookup])
    (fun s => if s = "g" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r78, halves, rats, thirds, defs_more,
      more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r78, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r78, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.1.4 #79 fails over `ℝ` at `g = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1214r79_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r79.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_1_4List.rubi1214r79 h
    (by simp [Rubi.Section1_2_1_4List.rubi1214r79, List.lookup])
    (fun s => if s = "g" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r79, halves, rats, thirds, defs_more,
      more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r79, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r79, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 1.2.2.1 #4 fails over `ℝ` at `b = 0` and `c = 0`, `n = 3`, `n2 = 6`, `p = 3 / 2`, `q = 4`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem r1221c4_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.r1221c4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_2_1.r1221c4 h
    (by simp [Rubi.Section1_2_2_1.r1221c4, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "n" then 3 else if s = "n2" then
      6 else if s = "p" then 3 / 2 else if s = "q" then 4 else 1)
    (by real_defined [Rubi.Section1_2_2_1.r1221c4, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.r1221c4, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_2_2_1.r1221c4, substAtF, List.lookup, root_one, halves, rats, thirds,
    defs_more, more_vals] at hΦ

/-- 1.2.2.1 #5 fails over `ℝ` at `b = 0` and `c = 0`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem r1221c5_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.r1221c5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_2_1.r1221c5 h
    (by simp [Rubi.Section1_2_2_1.r1221c5, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "p" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_2_1.r1221c5, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.r1221c5, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_2_2_1.r1221c5, substAtF, List.lookup, root_one, halves, rats, thirds,
    defs_more, more_vals] at hΦ

/-- 1.2.2.3 #1 fails over `ℝ` at `b = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi1223r1_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_2_3.rubi1223r1 h
    (by simp [Rubi.Section1_2_2_3.rubi1223r1, List.lookup])
    (fun s => if s = "b" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r1, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r1, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section1_2_2_3.rubi1223r1, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

end OSR.Rubi.Section1StatedCounterexamplesH
