module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section5_5_1
public import OSR.Rubi.Stated.Section5_5_2
public import OSR.Rubi.Stated.Section7_5_1
public import OSR.Rubi.Stated.Section7_5_2

@[expose] public section

/-! # RUBI chapters 5 and 7: inverse functions of `1 / u`, refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in `OSR/Rubi/Stated/`. Each rule lacks
the condition that `d` or `e` is not zero: there the integrand is defined and the result divides by
zero. -/

namespace OSR.Rubi.Section5_7StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

private theorem int_one : ∃ n, Interp.real.toInt? 1 = some n :=
  ⟨1, (Interp.real.toInt?_eq _ _).2 (by norm_num)⟩

private theorem arccosh_one : Interp.real.fnDefined .arccosh 1 ∧
    Interp.real.fn .arccosh 1 = 0 := ⟨show (1 : ℝ) ≤ 1 from le_rfl, show Real.arcosh 1 = 0 by simp
      [Real.arcosh]⟩

private theorem arcsinh_one : Interp.real.fnDefined .arcsinh 1 ∧
    0 < Interp.real.fn .arcsinh 1 := ⟨trivial, Real.arsinh_pos_iff.2 one_pos⟩

private theorem arc_one : Interp.real.fnDefined .arccos 1 ∧ Interp.real.fnDefined .arcsin 1 ∧
    Interp.real.fn .arccos 1 = 0 ∧ 0 < Interp.real.fn .arcsin 1 := by
  refine ⟨show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num, show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num,
    Real.arccos_one, ?_⟩
  change 0 < Real.arcsin 1
  rw [Real.arcsin_one]
  positivity

private theorem arc_def {v : ℝ} (h : 1 / 2 < v) : Interp.real.fnDefined .arccos (v⁻¹ * (1 / 2)) ∧
    Interp.real.fnDefined .arcsin (v⁻¹ * (1 / 2)) := by
  have e : v⁻¹ * (1 / 2) = (2 * v)⁻¹ := by
    rw [mul_inv]
    ring
  rw [e]
  have h1 : 0 < (2 * v)⁻¹ := inv_pos.2 (by linarith)
  have h2 : (2 * v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h2⟩⟩

private theorem arcsinh_def (v : ℝ) : Interp.real.fnDefined .arcsinh v := trivial

/-- 7.5.2 #1 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r1_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_5_2.rubi752r1 h
    (by simp [Rubi.Section7_5_2.rubi752r1, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r1, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r1, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r1] at hΦ

/-- 7.5.2 #2 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r2_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_5_2.rubi752r2 h
    (by simp [Rubi.Section7_5_2.rubi752r2, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r2, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r2, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r2] at hΦ

/-- 7.5.2 #3 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r3_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section7_5_2.rubi752r3 h
    (by simp [Rubi.Section7_5_2.rubi752r3, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r3, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r3, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r3] at hΦ

/-- 7.5.2 #4 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r4_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section7_5_2.rubi752r4 h
    (by simp [Rubi.Section7_5_2.rubi752r4, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r4, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r4, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r4] at hΦ

/-- 7.5.2 #7 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r7_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section7_5_2.rubi752r7 h
    (by simp [Rubi.Section7_5_2.rubi752r7, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r7, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r7, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r7] at hΦ

/-- 7.5.2 #8 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r8_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section7_5_2.rubi752r8 h
    (by simp [Rubi.Section7_5_2.rubi752r8, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r8, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r8, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r8] at hΦ

/-- 7.5.2 #11 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r11_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section7_5_2.rubi752r11 h
    (by simp [Rubi.Section7_5_2.rubi752r11, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r11, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r11, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r11] at hΦ

/-- 7.5.2 #12 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi752r12_counterexample_holdsF_real : ¬Rubi.Section7_5_2.rubi752r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section7_5_2.rubi752r12 h
    (by simp [Rubi.Section7_5_2.rubi752r12, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section7_5_2.rubi752r12, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_2.rubi752r12, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_2.rubi752r12] at hΦ

/-- 5.5.2 #1 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r1_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section5_5_2.rubi552r1 h
    (by simp [Rubi.Section5_5_2.rubi552r1, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r1, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r1, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r1] at hΦ

/-- 5.5.2 #2 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r2_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section5_5_2.rubi552r2 h
    (by simp [Rubi.Section5_5_2.rubi552r2, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r2, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r2, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r2] at hΦ

/-- 5.5.2 #3 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r3_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section5_5_2.rubi552r3 h
    (by simp [Rubi.Section5_5_2.rubi552r3, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r3, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r3, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r3] at hΦ

/-- 5.5.2 #4 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r4_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section5_5_2.rubi552r4 h
    (by simp [Rubi.Section5_5_2.rubi552r4, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r4, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r4, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r4] at hΦ

/-- 5.5.2 #7 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r7_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section5_5_2.rubi552r7 h
    (by simp [Rubi.Section5_5_2.rubi552r7, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r7, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r7, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r7] at hΦ

/-- 5.5.2 #8 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r8_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section5_5_2.rubi552r8 h
    (by simp [Rubi.Section5_5_2.rubi552r8, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r8, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r8, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r8] at hΦ

/-- 5.5.2 #11 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r11_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section5_5_2.rubi552r11 h
    (by simp [Rubi.Section5_5_2.rubi552r11, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r11, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r11, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r11] at hΦ

/-- 5.5.2 #12 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi552r12_counterexample_holdsF_real : ¬Rubi.Section5_5_2.rubi552r12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined Rubi.Section5_5_2.rubi552r12 h
    (by simp [Rubi.Section5_5_2.rubi552r12, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [Rubi.Section5_5_2.rubi552r12, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_2.rubi552r12, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_2.rubi552r12] at hΦ

/-- 5.5.1 #13 fails over `ℝ` at `e = 0`, with `c = 2`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi551r13_counterexample_holdsF_real : ¬Rubi.Section5_5_1.rubi551r13.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section5_5_1.rubi551r13 h
    (by simp [Rubi.Section5_5_1.rubi551r13, List.lookup])
    (fun s => if s = "e" then 0 else if s = "c" then 2 else 1)
    (by real_defined [Rubi.Section5_5_1.rubi551r13, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_1.rubi551r13, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_1.rubi551r13] at hΦ

/-- 5.5.1 #14 fails over `ℝ` at `e = 0`, with `c = 2`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi551r14_counterexample_holdsF_real : ¬Rubi.Section5_5_1.rubi551r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section5_5_1.rubi551r14 h
    (by simp [Rubi.Section5_5_1.rubi551r14, List.lookup])
    (fun s => if s = "e" then 0 else if s = "c" then 2 else 1)
    (by real_defined [Rubi.Section5_5_1.rubi551r14, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section5_5_1.rubi551r14, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section5_5_1.rubi551r14] at hΦ

/-- 7.5.1 #14 fails over `ℝ` at `e = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi751r14_counterexample_holdsF_real : ¬Rubi.Section7_5_1.rubi751r14.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section7_5_1.rubi751r14 h
    (by simp [Rubi.Section7_5_1.rubi751r14, List.lookup])
    (fun s => if s = "e" then 0 else 1)
    (by real_defined [Rubi.Section7_5_1.rubi751r14, int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Rubi.Section7_5_1.rubi751r14, h0, h0.ne', pow_pos h0 2, arccosh_one,
        arcsinh_one, arc_one, arc_def h1, arcsinh_def])
  real_defined [Rubi.Section7_5_1.rubi751r14] at hΦ

end OSR.Rubi.Section5_7StatedCounterexamples
