module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import OSR.Calculus
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C5.S5_5.Lemmas
public import OSR.Rubi.C5.S5_5_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseTrigonometric
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_5_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.5.2 #5: rewriting as the same integral. -/
theorem rubi552r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi552r5_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi552r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #6: rewriting as the same integral. -/
theorem rubi552r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi552r6_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi552r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #13: rewriting as the same integral. -/
theorem rubi552r13_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions
      rule13.body rule13.result
      rule13.integrals := by
  intro env hcs t hF
  simp [rule13, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule13_fractional_real : rule13.HoldsF .real :=
  rubi552r13_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_fractional_complex : rule13.HoldsF .complex :=
  rubi552r13_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 5.5.2 #14: rewriting as the same integral. -/
theorem rubi552r14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions
      rule14.body rule14.result
      rule14.integrals := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule14_fractional_real : rule14.HoldsF .real :=
  rubi552r14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  rubi552r14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 5.5.2 #1 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule1_fractional_counterexample_real : ¬rule1.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule1 h
    (by simp [rule1, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule1, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule1, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule1] at hΦ

/-- 5.5.2 #2 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule2_fractional_counterexample_real : ¬rule2.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined rule2 h
    (by simp [rule2, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule2, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule2, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule2] at hΦ

/-- 5.5.2 #3 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule3_fractional_counterexample_real : ¬rule3.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined rule3 h
    (by simp [rule3, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule3, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule3, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule3] at hΦ

/-- 5.5.2 #4 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule4_fractional_counterexample_real : ¬rule4.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined rule4 h
    (by simp [rule4, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule4, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule4, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule4] at hΦ

/-- 5.5.2 #7 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule7_fractional_counterexample_real : ¬rule7.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined rule7 h
    (by simp [rule7, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [rule7, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule7, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule7] at hΦ

/-- 5.5.2 #8 fails over `ℝ` at `d = 0` and `f = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule8_fractional_counterexample_real : ¬rule8.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined rule8 h
    (by simp [rule8, List.lookup])
    (fun s => if s = "d" then 0 else if s = "f" then 0 else 1)
    (by real_defined [rule8, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule8, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule8] at hΦ

/-- 5.5.2 #11 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule11_fractional_counterexample_real : ¬rule11.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined rule11 h
    (by simp [rule11, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule11, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule11, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule11] at hΦ

/-- 5.5.2 #12 fails over `ℝ` at `d = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rule12_fractional_counterexample_real : ¬rule12.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := subst_defined rule12 h
    (by simp [rule12, List.lookup])
    (fun s => if s = "d" then 0 else 1)
    (by real_defined [rule12, Toolkit.int_one])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rule12, h0, h0.ne', pow_pos h0 2, Toolkit.arccosh_one,
        Toolkit.arcsinh_one, Toolkit.arc_one, Toolkit.arc_def h1, Toolkit.arcsinh_def])
  real_defined [rule12] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 5.5.2 #15: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rule15_fractional_real : rule15.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule15.conditions
    rule15.body rule15.result
      rule15.integrals
  intro env hcs t hF
  simp [rule15, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arccos_eq, S5_5.acosD_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

/-- 5.5.2 #16: the argument `(c / (a + b x^n))⁻¹` is `a/c + b x^n / c`. -/
theorem rule16_fractional_real : rule16.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule16.conditions
    rule16.body rule16.result
      rule16.integrals
  intro env hcs t hF
  simp [rule16, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arcsin_eq, S5_5.asinD_r] at *
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c * (a + b * x ^ n)⁻¹ ≠ 0 :=
    h3.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h
  have c0 : c ≠ 0 := left_ne_zero_of_mul hb.self_of_nhds
  have e : ∀ x : ℝ, a * c⁻¹ + b * x ^ n * c⁻¹ = (c * (a + b * x ^ n)⁻¹)⁻¹ := by
    intro x
    rw [mul_inv, inv_inv]
    ring
  simp only [e]
  exact ⟨⟨⟨⟨Or.inl c0, h1, Or.inl c0⟩, h4⟩, h5⟩, fun Φ h => h⟩

end

end OSR.Rubi.S5_5_2
