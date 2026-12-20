module

public import OSR.FractionalPower.RealCounterexample
public import OSR.Rubi.Stated.Section1_2_2_3

@[expose] public section

/-! # RUBI 1.2.2.3: rules refuted as stated

Counterexamples under `fractional_powers/1` to rules stated in
`OSR/Rubi/Stated/Section1_2_2_3.lean`. -/

namespace OSR.Rubi.Section1_2_2_3StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

private theorem root_sq {u v : ℝ} (hv : 0 ≤ v) (h : u = v ^ 2) : Interp.real.root u 2 = v := by
  change Real.sqrt u = v
  rw [h, Real.sqrt_sq hv]

private theorem pow_four (u : ℝ) : PowerExt.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

/-- If a rule holds, its new integrands are defined at `1` when its integrand is defined near
`1`. -/
private theorem rec_integral_defined {I : Interp ℝ} {P : PowerExt I} (r : CRule)
    (h : AntiderivRecHoldsF I P r.x r.conditions r.body r.result r.integrals) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, CondF I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedF I P (Function.update env r.x v) r.body) :
    ∀ i ∈ r.integrals, DefinedF I P (Function.update env r.x 1) i.2 :=
  fun i hi => ((h env hcs 1 (near_one hF)).1 i hi).self_of_nhds

private theorem pow_bounds {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 16 := by
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨by linarith, h3, h4, by nlinarith, by nlinarith⟩

/-- 1.2.2.3 #62 fails over `ℝ` at `c = 0` and `e = 0`, with `1` for every other parameter: the
  integrand is
defined near `x = 1`, and the new integrand divides by zero. -/
theorem rubi1223r62_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r62.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  have hΦ := rec_integral_defined Rubi.Section1_2_2_3.rubi1223r62 h
    (fun s => if s = "c" then 0 else if s = "e" then 0 else 1)
    (by simp [Rubi.Section1_2_2_3.rubi1223r62, CondF, DefinedF, evalF, real_lt, real_pow,
      real_powDefined])
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < 1 + v ^ 2 := by positivity
      simp [Rubi.Section1_2_2_3.rubi1223r62, DefinedF, evalF, pow_four, real_pow, h3.ne', h0.ne'])
  simp [Rubi.Section1_2_2_3.rubi1223r62, DefinedF, evalF, real_rootDefined, real_powDefined,
    real_pow, r1] at hΦ

/-- 1.2.2.3 #65 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand divides by zero. -/
theorem rubi1223r65_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r65.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  have hΦ := rec_integral_defined Rubi.Section1_2_2_3.rubi1223r65 h
    (fun s => if s = "c" then 0 else 1)
    (by simp [Rubi.Section1_2_2_3.rubi1223r65, CondF, DefinedF, evalF, real_lt, real_pow,
      real_powDefined])
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < 1 + v ^ 2 := by positivity
      simp [Rubi.Section1_2_2_3.rubi1223r65, DefinedF, evalF, pow_four, real_pow, h3.ne', h0.ne'])
  simp [Rubi.Section1_2_2_3.rubi1223r65, DefinedF, evalF, real_rootDefined, real_powDefined,
    real_pow, r1] at hΦ

/-- 1.2.2.3 #95 fails over `ℝ` at `a = -1/16` and `d = -1/4`, with `1` for every other parameter:
  the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem rubi1223r95_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.rubi1223r95.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_2_3.rubi1223r95 h
    (by simp [Rubi.Section1_2_2_3.rubi1223r95, List.lookup])
    (fun s => if s = "a" then -1 / 16 else if s = "d" then -1 / 4 else 1)
    (by simp [Rubi.Section1_2_2_3.rubi1223r95, CondF, DefinedF, evalF, real_lt]; norm_num)
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < -1 / 16 + v ^ 4 := by linarith
      have h4 : 0 < -1 / 4 + v ^ 2 := by linarith
      simp [Rubi.Section1_2_2_3.rubi1223r95, DefinedF, evalF, pow_four, real_rootDefined, real_pow,
        h3.le, h0.ne']
      simp [real_root_ne h3, h4.ne'])
  simp [Rubi.Section1_2_2_3.rubi1223r95, DefinedF, evalF, recEnv, real_rootDefined,
    real_powDefined] at hΦ
  norm_num [r1, r2] at hΦ

/-- 1.2.2.3 #c69 fails over `ℝ` at `a = 16`, `c = -1` and `e = 0`, with `1` for every other
  parameter: the integrand is
defined near `x = 1`, and the result divides by zero. -/
theorem r1223c69_counterexample_holdsF_real : ¬Rubi.Section1_2_2_3.r1223c69.HoldsF .real := by
  intro h
  have r1 : Interp.real.root 1 2 = 1 := root_sq (by norm_num) (by norm_num)
  have r2 : Interp.real.root (1 / 16) 2 = 1 / 4 := root_sq (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ⟩ := rec_defined Rubi.Section1_2_2_3.r1223c69 h
    (by simp [Rubi.Section1_2_2_3.r1223c69, List.lookup])
    (fun s => if s = "a" then 16 else if s = "c" then -1 else if s = "e" then 0 else 1)
    (by simp [Rubi.Section1_2_2_3.r1223c69, CondF, DefinedF, evalF, real_lt, real_pow,
      real_powDefined])
    (fun v h1 h2 => by
      obtain ⟨h0, k1, k2, k3, k4⟩ := pow_bounds h1 h2
      have h3 : 0 < 16 + -v ^ 4 := by linarith
      simp [Rubi.Section1_2_2_3.r1223c69, DefinedF, evalF, pow_four, real_rootDefined, real_pow,
        h3.le, h0.ne'])
  simp [Rubi.Section1_2_2_3.r1223c69, DefinedF, evalF, recEnv, real_powDefined, real_pow] at hΦ

end OSR.Rubi.Section1_2_2_3StatedCounterexamples
