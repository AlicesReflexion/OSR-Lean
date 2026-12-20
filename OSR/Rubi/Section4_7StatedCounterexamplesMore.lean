module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section4_1_0_2
public import OSR.Rubi.Stated.Section4_1_1_2
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_3_1
public import OSR.Rubi.Stated.Section4_1_4_2
public import OSR.Rubi.Stated.Section4_1_6
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_2_1
public import OSR.Rubi.Stated.Section4_5_2_2
public import OSR.Rubi.Stated.Section4_7_8
public import OSR.Rubi.Stated.Section7_1_5
public import OSR.Rubi.Stated.Section7_2_3
public import OSR.Rubi.Stated.Section7_2_4
public import OSR.Rubi.Stated.Section7_2_5
public import OSR.Rubi.Stated.Section7_3_3
public import OSR.Rubi.Stated.Section7_3_7

@[expose] public section

/-! # RUBI chapters 4 to 7, more rules, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1`, and the result or the new integrand is not defined there. -/

namespace OSR.Rubi.Section4_7StatedCounterexamplesMore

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

/-- 4.1.0.2 #5 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4102r5_counterexample_holdsF_real : ¬Rubi.Section4_1_0_2.rubi4102r5.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_0_2.rubi4102r5 h
    (by simp [Rubi.Section4_1_0_2.rubi4102r5, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_0_2.rubi4102r5, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_0_2.rubi4102r5, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section4_1_0_2.rubi4102r5, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.1.2 #19 fails over `ℝ` at `f = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r19_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_1_2.rubi4112r19 h
    (by simp [Rubi.Section4_1_1_2.rubi4112r19, List.lookup])
    (fun s => if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r19, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r19, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_1_2.rubi4112r19, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.1.2 #20 fails over `ℝ` at `f = 0`, `p = 3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4112r20_counterexample_holdsF_real : ¬Rubi.Section4_1_1_2.rubi4112r20.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_1_2.rubi4112r20 h
    (by simp [Rubi.Section4_1_1_2.rubi4112r20, List.lookup])
    (fun s => if s = "f" then 0 else if s = "p" then 3 else 1)
    (by real_defined [Rubi.Section4_1_1_2.rubi4112r20, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_1_2.rubi4112r20, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_1_2.rubi4112r20, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #38 fails over `ℝ` at `f = 0`, `c = 5`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r38_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r38.HoldsF .real := by
  intro h
  have hΦ := plain_defined Rubi.Section4_1_2_1.rubi4121r38 h
    (fun s => if s = "f" then 0 else if s = "c" then 5 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r38, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r38, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r38, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #61 fails over `ℝ` at `f = 0`, `b = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r61_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r61.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_2_1.rubi4121r61 h
    (by simp [Rubi.Section4_1_2_1.rubi4121r61, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r61, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r61, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r61, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #64 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r64_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r64.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_2_1.rubi4121r64 h
    (by simp [Rubi.Section4_1_2_1.rubi4121r64, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r64, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r64, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r64, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #65 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r65_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r65.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_2_1.rubi4121r65 h
    (by simp [Rubi.Section4_1_2_1.rubi4121r65, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r65, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r65, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r65, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #67 fails over `ℝ` at `f = 0`, `b = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r67_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r67.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_2_1.rubi4121r67 h
    (by simp [Rubi.Section4_1_2_1.rubi4121r67, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r67, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r67, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r67, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #71 fails over `ℝ` at `d = 0` and `f = 0`, `b = 3`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r71_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r71.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_2_1.rubi4121r71 h
    (by simp [Rubi.Section4_1_2_1.rubi4121r71, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else if s = "b" then 3 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r71, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r71, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r71, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.2.1 #87 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4121r87_counterexample_holdsF_real : ¬Rubi.Section4_1_2_1.rubi4121r87.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_2_1.rubi4121r87 h
    (by simp [Rubi.Section4_1_2_1.rubi4121r87, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_2_1.rubi4121r87, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_2_1.rubi4121r87, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_2_1.rubi4121r87, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.3.1 #27 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4131r27_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r27.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_3_1.rubi4131r27 h
    (by simp [Rubi.Section4_1_3_1.rubi4131r27, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r27, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r27, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_3_1.rubi4131r27, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.3.1 #28 fails over `ℝ` at `f = 0`, `b = 1 / 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4131r28_counterexample_holdsF_real : ¬Rubi.Section4_1_3_1.rubi4131r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_3_1.rubi4131r28 h
    (by simp [Rubi.Section4_1_3_1.rubi4131r28, List.lookup])
    (fun s => if s = "f" then 0 else if s = "b" then 1 / 2 else 1)
    (by real_defined [Rubi.Section4_1_3_1.rubi4131r28, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_3_1.rubi4131r28, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_3_1.rubi4131r28, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.4.2 #23 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r23_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r23.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_4_2.rubi4142r23 h
    (by simp [Rubi.Section4_1_4_2.rubi4142r23, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r23, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r23, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_4_2.rubi4142r23, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.4.2 #24 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r24_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r24.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_4_2.rubi4142r24 h
    (by simp [Rubi.Section4_1_4_2.rubi4142r24, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r24, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r24, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_4_2.rubi4142r24, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.4.2 #25 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r25_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_4_2.rubi4142r25 h
    (by simp [Rubi.Section4_1_4_2.rubi4142r25, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r25, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r25, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_4_2.rubi4142r25, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.4.2 #26 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4142r26_counterexample_holdsF_real : ¬Rubi.Section4_1_4_2.rubi4142r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_4_2.rubi4142r26 h
    (by simp [Rubi.Section4_1_4_2.rubi4142r26, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_1_4_2.rubi4142r26, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_4_2.rubi4142r26, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_1_4_2.rubi4142r26, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.1.6 #13 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi416r13_counterexample_holdsF_real : ¬Rubi.Section4_1_6.rubi416r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_1_6.rubi416r13 h
    (by simp [Rubi.Section4_1_6.rubi416r13, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section4_1_6.rubi416r13, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_1_6.rubi416r13, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section4_1_6.rubi416r13, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.1.2 #64 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r64_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r64.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_1_2.rubi4512r64 h
    (by simp [Rubi.Section4_5_1_2.rubi4512r64, List.lookup])
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r64, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r64, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_1_2.rubi4512r64, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.1.2 #78 fails over `ℝ` at `f = 0`, `a = 5 / 2`, `n = -7 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4512r78_counterexample_holdsF_real : ¬Rubi.Section4_5_1_2.rubi4512r78.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_1_2.rubi4512r78 h
    (by simp [Rubi.Section4_5_1_2.rubi4512r78, List.lookup])
    (fun s => if s = "f" then 0 else if s = "a" then 5 / 2 else if s = "n" then -7 / 2 else 1)
    (by real_defined [Rubi.Section4_5_1_2.rubi4512r78, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_1_2.rubi4512r78, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_1_2.rubi4512r78, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.1 #25 fails over `ℝ` at `c = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r25_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r25.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_1.rubi4521r25 h
    (by simp [Rubi.Section4_5_2_1.rubi4521r25, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r25, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r25, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_1.rubi4521r25, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.1 #26 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r26_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r26.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_1.rubi4521r26 h
    (by simp [Rubi.Section4_5_2_1.rubi4521r26, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r26, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r26, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_1.rubi4521r26, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.1 #37 fails over `ℝ` at `c = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r37_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_1.rubi4521r37 h
    (by simp [Rubi.Section4_5_2_1.rubi4521r37, List.lookup])
    (fun s => if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r37, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r37, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_1.rubi4521r37, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.1 #6 fails over `ℝ` at `f = 0`, `c = -1`, `n = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r6_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_1.rubi4521r6 h
    (by simp [Rubi.Section4_5_2_1.rubi4521r6, List.lookup])
    (fun s => if s = "f" then 0 else if s = "c" then -1 else if s = "n" then -3 / 2 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r6, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r6, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_1.rubi4521r6, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.1 #7 fails over `ℝ` at `f = 0`, `c = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r7_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_1.rubi4521r7 h
    (by simp [Rubi.Section4_5_2_1.rubi4521r7, List.lookup])
    (fun s => if s = "f" then 0 else if s = "c" then -1 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r7, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r7, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_1.rubi4521r7, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.1 #8 fails over `ℝ` at `f = 0`, `c = -1`, `n = -3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4521r8_counterexample_holdsF_real : ¬Rubi.Section4_5_2_1.rubi4521r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_1.rubi4521r8 h
    (by simp [Rubi.Section4_5_2_1.rubi4521r8, List.lookup])
    (fun s => if s = "f" then 0 else if s = "c" then -1 else if s = "n" then -3 / 2 else 1)
    (by real_defined [Rubi.Section4_5_2_1.rubi4521r8, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_1.rubi4521r8, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_1.rubi4521r8, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.2 #21 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4522r21_counterexample_holdsF_real : ¬Rubi.Section4_5_2_2.rubi4522r21.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_2.rubi4522r21 h
    (by simp [Rubi.Section4_5_2_2.rubi4522r21, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_2.rubi4522r21, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_2.rubi4522r21, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_2.rubi4522r21, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.2 #22 fails over `ℝ` at `a = 0` and `d = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4522r22_counterexample_holdsF_real : ¬Rubi.Section4_5_2_2.rubi4522r22.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_2.rubi4522r22 h
    (by simp [Rubi.Section4_5_2_2.rubi4522r22, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_2.rubi4522r22, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_2.rubi4522r22, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_2.rubi4522r22, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.2 #29 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4522r29_counterexample_holdsF_real : ¬Rubi.Section4_5_2_2.rubi4522r29.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_2.rubi4522r29 h
    (by simp [Rubi.Section4_5_2_2.rubi4522r29, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_2.rubi4522r29, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_2.rubi4522r29, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_2.rubi4522r29, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.5.2.2 #30 fails over `ℝ` at `a = 0` and `d = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi4522r30_counterexample_holdsF_real : ¬Rubi.Section4_5_2_2.rubi4522r30.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section4_5_2_2.rubi4522r30 h
    (by simp [Rubi.Section4_5_2_2.rubi4522r30, List.lookup])
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section4_5_2_2.rubi4522r30, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_5_2_2.rubi4522r30, h0, h0.ne', pow_pos h0 2, halves, rats,
        thirds, defs_more, more_vals])
  real_defined [Rubi.Section4_5_2_2.rubi4522r30, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 4.7.8 #16 fails over `ℝ` at `b = 0`, `m = -1`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi478r16_counterexample_holdsF_real : ¬Rubi.Section4_7_8.rubi478r16.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section4_7_8.rubi478r16 h
    (fun s => if s = "b" then 0 else if s = "m" then -1 else 1)
    (by real_defined [Rubi.Section4_7_8.rubi478r16, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section4_7_8.rubi478r16, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section4_7_8.rubi478r16, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.1.5 #4 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi715r4_counterexample_holdsF_real : ¬Rubi.Section7_1_5.rubi715r4.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section7_1_5.rubi715r4 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section7_1_5.rubi715r4, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_1_5.rubi715r4, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section7_1_5.rubi715r4, substAtF, List.lookup, root_one, halves, rats, thirds,
    defs_more, more_vals] at hΦ

/-- 7.2.3 #16 fails over `ℝ` at `b = 0`, `c = 4`, `d2 = -3 / 4`, `e1 = 4`, `e2 = 3`, `n = -7 / 2`,
`p = -5 / 2`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi723r16_counterexample_holdsF_real : ¬Rubi.Section7_2_3.rubi723r16.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_2_3.rubi723r16 h
    (by simp [Rubi.Section7_2_3.rubi723r16, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" ∨ s = "e1" then 4 else if s = "d2" then -3 / 4 else
      if s = "e2" then 3 else if s = "n" then -7 / 2 else if s = "p" then -5 / 2 else 1)
    (by real_defined [Rubi.Section7_2_3.rubi723r16, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_2_3.rubi723r16, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section7_2_3.rubi723r16, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.2.4 #12 fails over `ℝ` at `b = 0`, `c = 5`, `d = -1 / 25`, `m = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi724r12_counterexample_holdsF_real : ¬Rubi.Section7_2_4.rubi724r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_2_4.rubi724r12 h
    (by simp [Rubi.Section7_2_4.rubi724r12, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 5 else if s = "d" then -1 / 25 else if s = "m"
      then -2 else 1)
    (by real_defined [Rubi.Section7_2_4.rubi724r12, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_2_4.rubi724r12, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section7_2_4.rubi724r12, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.2.4 #28 fails over `ℝ` at `b = 0`, `c = 5`, `d = -1 / 25`, `n = -2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`.
-/
theorem rubi724r28_counterexample_holdsF_real : ¬Rubi.Section7_2_4.rubi724r28.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_2_4.rubi724r28 h
    (by simp [Rubi.Section7_2_4.rubi724r28, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 5 else if s = "d" then -1 / 25 else if s = "n"
      then -2 else 1)
    (by real_defined [Rubi.Section7_2_4.rubi724r28, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_2_4.rubi724r28, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section7_2_4.rubi724r28, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.2.4 #37 fails over `ℝ` at `b = 0`, `c = 2`, `d2 = -3 / 4`, `e1 = 2`, `e2 = 3 / 2`, `n = -3`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi724r37_counterexample_holdsF_real : ¬Rubi.Section7_2_4.rubi724r37.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_2_4.rubi724r37 h
    (by simp [Rubi.Section7_2_4.rubi724r37, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" ∨ s = "e1" then 2 else if s = "d2" then -3 / 4 else
      if s = "e2" then 3 / 2 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section7_2_4.rubi724r37, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_2_4.rubi724r37, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section7_2_4.rubi724r37, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.2.5 #13 fails over `ℝ` at `b = 0`, `c = 4`, `d1 = 2`, `d2 = -1 / 2`, `e1 = 8`, `e2 = 2`, `f
= 2`, `n = -3`, with `1` for every other parameter: the integrand is defined near `x = 1`, and the
result is not defined at `x = 1`. -/
theorem rubi725r13_counterexample_holdsF_real : ¬Rubi.Section7_2_5.rubi725r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_2_5.rubi725r13 h
    (by simp [Rubi.Section7_2_5.rubi725r13, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 4 else if s = "d1" ∨ s = "e2" ∨ s = "f" then 2
      else if s = "d2" then -1 / 2 else if s = "e1" then 8 else if s = "n" then -3 else 1)
    (by real_defined [Rubi.Section7_2_5.rubi725r13, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_2_5.rubi725r13, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals, pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section7_2_5.rubi725r13, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.3.1 #19 fails over `ℝ` at `c = 0` and `e = 0`, `p = 4`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi731r19_counterexample_holdsF_real : ¬Rubi.Section7_3_3.rubi731r19.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_3_3.rubi731r19 h
    (by simp [Rubi.Section7_3_3.rubi731r19, List.lookup])
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "p" then 4 else 1)
    (by real_defined [Rubi.Section7_3_3.rubi731r19, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_3.rubi731r19, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section7_3_3.rubi731r19, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

/-- 7.3.4 #36 fails over `ℝ` at `b = 0` and `c = 0` and `f = 0`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi734r36_counterexample_holdsF_real : ¬Rubi.Section7_3_7.rubi734r36.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_3_7.rubi734r36 h
    (by simp [Rubi.Section7_3_7.rubi734r36, List.lookup])
    (fun s => if s = "b" then 0 else if s = "c" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section7_3_7.rubi734r36, halves, rats, thirds, defs_more, more_vals])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_3_7.rubi734r36, h0, h0.ne', pow_pos h0 2, halves, rats, thirds,
        defs_more, more_vals])
  real_defined [Rubi.Section7_3_7.rubi734r36, substAtF, List.lookup, root_one, halves, rats,
    thirds, defs_more, more_vals] at hΦ

end OSR.Rubi.Section4_7StatedCounterexamplesMore
