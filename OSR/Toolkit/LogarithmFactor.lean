module

public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Factors of the argument of a logarithm

`antiderivRecHoldsF_same` proves a rule that only writes its integrand differently.  Over ℂ the
factors `u^n/(v^n (u/v)^n)` and `(d z)^n/(d^n (z)^n)` do not change near a point where no power is on
its branch cut (`quotient_factor_eventually_const`, `power_factor_eventually_const`), so such a
factor may stand for a constant in the integral that remains. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A rule `∫ F = ∫ H`, for an `H` that has the value of `F` wherever `F` has one. -/
theorem antiderivRecHoldsF_same {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    {P : PowerExt I} {x n : String} {cs : List Cond} {F H : Expr} (hn : n ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, CondF I P env c) → ∀ v, DefinedF I P (Function.update env x v) F →
      DefinedF I P (Function.update env x v) H ∧
        evalF I P (Function.update env x v) H = evalF I P (Function.update env x v) F) :
    AntiderivRecHoldsF I P x cs F (.var n) [(n, H)] := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun v => trivial, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    exact hF.mono fun v hv => (h env hc v hv).1
  · rw [← (h env hc t hF.self_of_nhds).2]
    exact (hΦ (n, H) (by simp)).congr_of_eventuallyEq
      (.of_forall fun v => by simp [evalF, recEnv, Function.update_of_ne hn])

/-- A continuous logarithm of 1 is constant nearby. -/
theorem eventually_const_of_exp_eq_one {g : ℂ → ℂ} {t : ℂ} (hg : ContinuousAt g t)
    (h : ∀ᶠ v in 𝓝 t, Complex.exp (g v) = 1) : ∀ᶠ v in 𝓝 t, g v = g t := by
  have h1 : ∀ᶠ v in 𝓝 t, ‖g v - g t‖ < 1 := by
    simpa [dist_eq_norm] using hg.eventually (Metric.ball_mem_nhds (g t) one_pos)
  filter_upwards [h, h1] with v hv hn
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 hv
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h.self_of_nhds
  have e : g v - g t = ((j - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hj, hk]
    push_cast
    ring
  have h2 : ((|j - k| : ℤ) : ℝ) * (2 * Real.pi) < 1 := by
    have h3 : ‖g v - g t‖ = ((|j - k| : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [e, norm_mul, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    exact h3 ▸ hn
  have h4 : j - k = 0 := by
    by_contra h0
    have h5 : (1 : ℝ) ≤ ((|j - k| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.pi_gt_three]
  rw [h4] at e
  exact sub_eq_zero.1 (by simpa using e)

/-- `u^n/(v^n (u/v)^n)` does not change near a point where `u`, `v`, and `u/v` are off the cut. -/
theorem quotient_factor_eventually_const {u v : ℂ → ℂ} {t : ℂ} (n : ℂ) (hu : ContinuousAt u t)
    (hv : ContinuousAt v t) (h1 : u t ∈ Complex.slitPlane) (h2 : v t ∈ Complex.slitPlane)
    (h3 : u t * (v t)⁻¹ ∈ Complex.slitPlane) :
    ∀ᶠ s in 𝓝 t, u s ^ n * (v s ^ n * (u s * (v s)⁻¹) ^ n)⁻¹ =
      u t ^ n * (v t ^ n * (u t * (v t)⁻¹) ^ n)⁻¹ := by
  have hq : ContinuousAt (fun s => u s * (v s)⁻¹) t := hu.mul (hv.inv₀ (Complex.slitPlane_ne_zero h2))
  have n1 := hu.eventually_ne (Complex.slitPlane_ne_zero h1)
  have n2 := hv.eventually_ne (Complex.slitPlane_ne_zero h2)
  have k := eventually_const_of_exp_eq_one (g := fun s => Complex.log (u s) - (Complex.log (v s) +
    Complex.log (u s * (v s)⁻¹))) ((hu.clog h1).sub ((hv.clog h2).add (hq.clog h3))) (by
      filter_upwards [n1, n2] with s a b
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log a, Complex.exp_log b,
        Complex.exp_log (mul_ne_zero a (inv_ne_zero b))]
      field_simp)
  have e : ∀ s, u s ≠ 0 → v s ≠ 0 → u s ^ n * (v s ^ n * (u s * (v s)⁻¹) ^ n)⁻¹ =
      Complex.exp ((Complex.log (u s) - (Complex.log (v s) + Complex.log (u s * (v s)⁻¹))) * n) := by
    intro s a b
    rw [Complex.cpow_def_of_ne_zero a, Complex.cpow_def_of_ne_zero b,
      Complex.cpow_def_of_ne_zero (mul_ne_zero a (inv_ne_zero b)), ← Complex.exp_add,
      ← Complex.exp_neg, ← Complex.exp_add]
    ring_nf
  filter_upwards [k, n1, n2] with s hs a b
  rw [e s a b, e t n1.self_of_nhds n2.self_of_nhds]
  exact congrArg (fun z => Complex.exp (z * n)) hs

/-- `(d z^m)^n/(d^n z^(m n))` does not change near a point where `d z^m` and `z` are off the cut. -/
theorem power_factor_eventually_const {z : ℂ → ℂ} {t d : ℂ} (m n : ℂ) (hd : d ≠ 0)
    (hz : ContinuousAt z t) (h1 : z t ∈ Complex.slitPlane) (h2 : d * z t ^ m ∈ Complex.slitPlane) :
    ∀ᶠ s in 𝓝 t, (d * z s ^ m) ^ n * (d ^ n * z s ^ (m * n))⁻¹ =
      (d * z t ^ m) ^ n * (d ^ n * z t ^ (m * n))⁻¹ := by
  have hq : ContinuousAt (fun s => d * z s ^ m) t := (hz.cpow continuousAt_const h1).const_mul d
  have n1 := hz.eventually_ne (Complex.slitPlane_ne_zero h1)
  have k := eventually_const_of_exp_eq_one (g := fun s => Complex.log (d * z s ^ m) - (Complex.log d +
    Complex.log (z s) * m)) ((hq.clog h2).sub (((hz.clog h1).mul_const m).const_add _)) (by
      filter_upwards [n1] with s a
      have b : z s ^ m ≠ 0 := by simp [Complex.cpow_eq_zero_iff, a]
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hd, Complex.exp_log (mul_ne_zero hd b),
        ← Complex.cpow_def_of_ne_zero a]
      exact div_self (mul_ne_zero hd b))
  have e : ∀ s, z s ≠ 0 → (d * z s ^ m) ^ n * (d ^ n * z s ^ (m * n))⁻¹ =
      Complex.exp ((Complex.log (d * z s ^ m) - (Complex.log d + Complex.log (z s) * m)) * n) := by
    intro s a
    have b : z s ^ m ≠ 0 := by simp [Complex.cpow_eq_zero_iff, a]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hd b) n, Complex.cpow_def_of_ne_zero hd,
      Complex.cpow_def_of_ne_zero a (m * n), ← Complex.exp_add, ← Complex.exp_neg, ← Complex.exp_add]
    ring_nf
  filter_upwards [k, n1] with s hs a
  rw [e s a, e t n1.self_of_nhds]
  exact congrArg (fun z => Complex.exp (z * n)) hs

end OSR.Toolkit
