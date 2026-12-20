module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_2_1_1
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_3

@[expose] public section

/-! # RUBI chapter 1, rules whose new integral is undefined, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks a
condition that some parameter or
combination of parameters is not zero: at the parameters given, the integrand is defined near
`x = 1` and the integrand on the right-hand side is not defined there. -/

namespace OSR.Rubi.Section1StatedCounterexamplesG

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

/-- 1.1.1.2 #11 fails over `ℝ` at `a = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1112c11_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.r1112c11.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_1_2.r1112c11 h
    (fun s => if s = "a" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_2.r1112c11, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.r1112c11, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.r1112c11, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.1.2 #33 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1112c33_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.r1112c33.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_1_2.r1112c33 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_2.r1112c33, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.r1112c33, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.r1112c33, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.1.2 #34 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1112c34_counterexample_holdsF_real : ¬Rubi.Section1_1_1_2.r1112c34.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_1_2.r1112c34 h
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_1_2.r1112c34, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_2.r1112c34, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_2.r1112c34, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.1.3 #22 fails over `ℝ` at `b = 0` and `f = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1113c22_counterexample_holdsF_real : ¬Rubi.Section1_1_1_3.r1113c22.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_1_3.r1113c22 h
    (fun s => if s = "b" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section1_1_1_3.r1113c22, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_1_3.r1113c22, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_1_3.r1113c22, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.2.7 #14 fails over `ℝ` at `a = 0` and `c = 0`, `p = -7 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1127r14_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r14.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_7.rubi1127r14 h
    (fun s => if s = "a" then 0 else if s = "c" then 0 else if s = "p" then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r14, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r14, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_7.rubi1127r14, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.7 #42 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1127r42_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r42.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_2_7.rubi1127r42 h
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r42, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r42, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_7.rubi1127r42, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.7 #43 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1127r43_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r43.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_2_7.rubi1127r43 h
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r43, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r43, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_7.rubi1127r43, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.7 #6 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1127r6_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r6.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_7.rubi1127r6 h
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r6, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r6, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_7.rubi1127r6, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.2.7 #64 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1127r64_counterexample_holdsF_real : ¬Rubi.Section1_1_2_7.rubi1127r64.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_7.rubi1127r64 h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_7.rubi1127r64, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_7.rubi1127r64, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_7.rubi1127r64, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.8 #1 fails over `ℝ` at `a = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1128r1_counterexample_holdsF_real : ¬Rubi.Section1_1_2_8.rubi1128r1.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_8.rubi1128r1 h
    (fun s => if s = "a" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r1, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r1, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r1, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.2.8 #124 fails over `ℝ` at `b = 0` and `d = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1128r124_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r124.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_2_8.rubi1128r124 h
    (fun s => if s = "b" then 0 else if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r124, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r124, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r124, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.8 #169 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1128r169_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r169.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_8.rubi1128r169 h
    (fun s => 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r169, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r169, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r169, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.8 #172 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1128r172_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_8.rubi1128r172.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_8.rubi1128r172 h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [Rubi.Section1_1_2_8.rubi1128r172, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_8.rubi1128r172, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_8.rubi1128r172, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.9 #1 fails over `ℝ` at `a = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1129r1_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r1.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_1_2_9.rubi1129r1 h
    (fun s => if s = "a" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r1, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r1, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r1, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.1.2.9 #142 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1129r142_counterexample_holdsF_real :
    ¬Rubi.Section1_1_2_9.rubi1129r142.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_2_9.rubi1129r142 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r142, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r142, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r142, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.1.2.9 #98 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1129r98_counterexample_holdsF_real : ¬Rubi.Section1_1_2_9.rubi1129r98.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_1_2_9.rubi1129r98 h
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_1_2_9.rubi1129r98, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_1_2_9.rubi1129r98, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_1_2_9.rubi1129r98, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.1 #20 fails over `ℝ` at `b = 2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1211c20_counterexample_holdsF_real : ¬Rubi.Section1_2_1_1.r1211c20.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_1.r1211c20 h
    (fun s => if s = "b" then 2 else 1)
    (by real_defined [Rubi.Section1_2_1_1.r1211c20, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_1.r1211c20, h0, h0.ne', pow_pos h0 2, halves, rats, pow_four
        v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_1.r1211c20, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.1 #9 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1211c9_counterexample_holdsF_real : ¬Rubi.Section1_2_1_1.r1211c9.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_1.r1211c9 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_1.r1211c9, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_1.r1211c9, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_1.r1211c9, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #16 fails over `ℝ` at `b = 0` and `c = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c16_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c16.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_2.r1212c16 h
    (fun s => if s = "b" then 0 else if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c16, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c16, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c16, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #25 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c25_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c25.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.r1212c25 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c25, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c25, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c25, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #31 fails over `ℝ` at `a = 0` and `d = 0`, `p = -2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem r1212c31_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c31.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.r1212c31 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "p" then -2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c31, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c31, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c31, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #40 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c40_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c40.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_2.r1212c40 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c40, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c40, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c40, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #54 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c54_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c54.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_2.r1212c54 h
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c54, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c54, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c54, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #57 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c57_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c57.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_2.r1212c57 h
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c57, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c57, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.r1212c57, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #62 fails over `ℝ` at `e = 0`, `b = 2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem r1212c62_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.r1212c62.HoldsF .real := by
  intro h
  have hΦ := subst_integral_defined Rubi.Section1_2_1_2.r1212c62 h
    (fun s => if s = "e" then 0 else if s = "b" then 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.r1212c62, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.r1212c62, h0, h0.ne', pow_pos h0 2, halves, rats, pow_four
        v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_2.r1212c62, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.1.2 #126 fails over `ℝ` at `a = 0`, `m = -3`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1212r126_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_2.rubi1212r126.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.rubi1212r126 h
    (fun s => if s = "a" then 0 else if s = "m" then -3 else if s = "p" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r126, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r126, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r126, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.2 #27 fails over `ℝ` at `a = 0` and `d = 0`, `p = -7 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1212r27_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r27.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.rubi1212r27 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "p" then -7 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r27, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r27, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r27, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.2 #48 fails over `ℝ` at `c = 0` and `e = 0`, `m = -5 / 2`, `p = -1 / 2`, with `1` for
every other parameter: the integrand is defined near `x = 1`, and the new integrand is not defined
at `x = 1`. -/
theorem rubi1212r48_counterexample_holdsF_real : ¬Rubi.Section1_2_1_2.rubi1212r48.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_2.rubi1212r48 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -5 / 2 else if s = "p"
      then -1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_2.rubi1212r48, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_2.rubi1212r48, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_2.rubi1212r48, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.4 #21 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1214r21_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1214r21.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4.rubi1214r21 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1214r21, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1214r21, h0, h0.ne', pow_pos h0 2, halves, rats,
        pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_4.rubi1214r21, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.4 #22 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1214r22_counterexample_holdsF_real : ¬Rubi.Section1_2_1_4.rubi1214r22.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4.rubi1214r22 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_4.rubi1214r22, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4.rubi1214r22, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4.rubi1214r22, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.4 #3 fails over `ℝ` at `a = 0` and `d = 0`, `n = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1214r3_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r3.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4List.rubi1214r3 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "n" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r3, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r3, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r3, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.4 #44 fails over `ℝ` at `c = 0` and `e = 0`, `m = -5 / 2`, `n = -1 / 2`, `p = -3 / 2`,
with `1` for every other parameter: the integrand is defined near `x = 1`, and the new integrand
is not defined at `x = 1`. -/
theorem rubi1214r44_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r44.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4List.rubi1214r44 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else if s = "m" then -5 / 2 else if s = "n"
      then -1 / 2 else if s = "p" then -3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r44, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r44, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r44, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.4 #5 fails over `ℝ` at `a = 0` and `d = 0`, `p = 5 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1214r5_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r5.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4List.rubi1214r5 h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "p" then 5 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r5, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r5, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r5, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- rubi1214r6Old fails over `ℝ` at `a = 0` and `d = 0`, `p = 3 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`.
-/
theorem rubi1214r6Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r6Old.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4List.rubi1214r6Old h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "p" then 3 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r6Old, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r6Old, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r6Old, substAtF, List.lookup, root_one, halves,
    rats] at hΦ

/-- rubi1214r7Old fails over `ℝ` at `a = 0` and `d = 0`, `m = -2`, `p = 1 / 2`, with `1` for every
other parameter: the integrand is defined near `x = 1`, and the new integrand is not defined at `x
= 1`. -/
theorem rubi1214r7Old_counterexample_holdsF_real :
    ¬Rubi.Section1_2_1_4List.rubi1214r7Old.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_4List.rubi1214r7Old h
    (fun s => if s = "a" then 0 else if s = "d" then 0 else if s = "m" then -2 else if s = "p" then
      1 / 2 else 1)
    (by real_defined [Rubi.Section1_2_1_4List.rubi1214r7Old, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_4List.rubi1214r7Old, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_4List.rubi1214r7Old, substAtF, List.lookup, root_one, halves,
    rats] at hΦ

/-- 1.2.1.5 #51 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1215r51_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1215r51.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_5.rubi1215r51 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1215r51, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1215r51, h0, h0.ne', pow_pos h0 2, halves, rats,
        pow_four v]
      have hn := near_facts h1 h2
      real_near hn)
  real_defined [Rubi.Section1_2_1_5.rubi1215r51, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.1.5 #53 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1215r53_counterexample_holdsF_real : ¬Rubi.Section1_2_1_5.rubi1215r53.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_1_5.rubi1215r53 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_1_5.rubi1215r53, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_1_5.rubi1215r53, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_1_5.rubi1215r53, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

/-- 1.2.2.1 #6 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1221r6_counterexample_holdsF_real : ¬Rubi.Section1_2_2_1.rubi1221r6.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_2_1.rubi1221r6 h
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [Rubi.Section1_2_2_1.rubi1221r6, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_1.rubi1221r6, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_1.rubi1221r6, substAtF, List.lookup, root_one, halves, rats] at hΦ

/-- 1.2.2.3 #55 fails over `ℝ` at `p = 5 / 2`, `q = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi1223r55_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r55.HoldsF .real := by
  intro h
  have hΦ := rec_integral_defined Rubi.Section1_2_2_3.rubi1223r55 h
    (fun s => if s = "p" then 5 / 2 else if s = "q" then -3 else 1)
    (by real_defined [Rubi.Section1_2_2_3.rubi1223r55, halves, rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section1_2_2_3.rubi1223r55, h0, h0.ne', pow_pos h0 2, halves, rats])
  real_defined [Rubi.Section1_2_2_3.rubi1223r55, substAtF, List.lookup, root_one, halves, rats]
    at hΦ

end OSR.Rubi.Section1StatedCounterexamplesG
