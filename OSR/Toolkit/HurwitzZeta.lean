module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import OSR.Toolkit.PolyGamma

@[expose] public section

/-!
# The Hurwitz zeta function `ζ(s, a)` for `Re a > 0`

For `Re s > 1` it is `Σ (n + a)^(-s)`.  The value for every other `s ≠ 1` comes from
`∂ζ(s, a)/∂a = -s ζ(s + 1, a)` and `ζ(s, 1) = ζ(s)`, Mathlib's Riemann zeta function:

  `ζ(s, a) = ζ(s) - s ∫₁ᵃ ζ(s + 1, t) dt`,

used as often as needed to reach `Re s > 1`; it starts from `ζ(0, a) = 1/2 - a` if `s` is an integer
`≤ 0`.  `hasDerivAt_hurwitz` is the derivative in `a`, and `hurwitz_two` is `ζ(2, a) = ψ⁽¹⁾(a)`.
-/

namespace OSR.Toolkit

open Complex Filter Topology Set OSR.ThirdParty.LeanDLMF

theorem isOpen_re_pos (δ : ℝ) : IsOpen {a : ℂ | δ < a.re} := isOpen_lt continuous_const continuous_re

theorem preconnected_re_pos (δ : ℝ) : IsPreconnected {a : ℂ | δ < a.re} :=
  (convex_halfSpace_re_gt δ).isPreconnected

theorem natCast_add_ne_zero {a : ℂ} (ha : 0 < a.re) (n : ℕ) : (n : ℂ) + a ≠ 0 := fun h => by
  have := congrArg re h
  simp only [add_re, natCast_re, zero_re] at this
  linarith [n.cast_nonneg (α := ℝ)]

/-- The terms of the series, uniformly for `Re a > δ`. -/
theorem norm_natCast_add_cpow_le {a : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : δ < a.re) {s : ℂ}
    (hs : 0 < s.re) (n : ℕ) :
    ‖((n : ℂ) + a) ^ (-s)‖ ≤ Real.exp (Real.pi * |s.im|) * (1 / |(n : ℝ) + δ| ^ s.re) := by
  have h0 := natCast_add_ne_zero (hδ.trans ha) n
  have hp : 0 < (n : ℝ) + δ := by positivity
  have h1 : (n : ℝ) + δ ≤ ‖(n : ℂ) + a‖ :=
    le_trans (by simp only [add_re, natCast_re]; linarith) (re_le_norm ((n : ℂ) + a))
  rw [norm_cpow_of_ne_zero h0, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg, abs_of_pos hp,
    mul_comm, one_div, ← Real.rpow_neg hp.le]
  refine mul_le_mul (Real.exp_le_exp.2 ?_)
    (Real.rpow_le_rpow_of_nonpos hp h1 (by linarith)) (by positivity) (by positivity)
  calc -(arg (n + a) * -s.im) ≤ |arg (n + a) * s.im| := by
        rw [mul_neg, neg_neg]; exact le_abs_self _
    _ ≤ Real.pi * |s.im| := by
        rw [abs_mul]; gcongr; exact abs_arg_le_pi _

theorem summable_natCast_add_bound {δ : ℝ} {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => Real.exp (Real.pi * |s.im|) * (1 / |(n : ℝ) + δ| ^ s.re) :=
  ((Real.summable_one_div_nat_add_rpow δ s.re).2 hs).mul_left _

/-- `Σ (n + a)^(-s)`. -/
noncomputable def hurwitzSeries (s a : ℂ) : ℂ := ∑' n : ℕ, ((n : ℂ) + a) ^ (-s)

theorem hasDerivAt_hurwitzSeries {s a : ℂ} (hs : 1 < s.re) (ha : 0 < a.re) :
    HasDerivAt (hurwitzSeries s) (-s * hurwitzSeries (s + 1) a) a := by
  have hδ : 0 < a.re / 2 := by linarith
  have hs1 : 1 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have h0 : ∀ n : ℕ, ‖((n : ℂ) + a) ^ (-s)‖ ≤ _ :=
    norm_natCast_add_cpow_le hδ (by linarith) (by linarith)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) y => ((n : ℂ) + y) ^ (-s))
    (g' := fun (n : ℕ) y => -s * ((n : ℂ) + y) ^ (-(s + 1)))
    ((summable_natCast_add_bound (δ := a.re / 2) hs1).mul_left ‖-s‖)
    (isOpen_re_pos (a.re / 2)) (preconnected_re_pos _) (fun n y hy => ?_) (fun n y hy => ?_)
    (y₀ := a) (by simp only [mem_ofPred_eq]; linarith)
    (.of_norm_bounded (summable_natCast_add_bound (δ := a.re / 2) hs) h0)
    (y := a) (by simp only [mem_ofPred_eq]; linarith)
  · rw [hurwitzSeries, ← tsum_mul_left]
    exact h
  · have hy' : 0 < y.re := hδ.trans hy
    have h2 : (n : ℂ) + y ∈ slitPlane := .inl (by
      simp only [add_re, natCast_re]; positivity)
    refine (((hasDerivAt_id y).const_add (n : ℂ)).cpow_const (c := -s) h2).congr_deriv ?_
    rw [mul_one, show -s - 1 = -(s + 1) by ring]
    rfl
  · rw [norm_mul]
    gcongr
    exact norm_natCast_add_cpow_le hδ hy (by linarith) n

theorem hurwitzSeries_one {s : ℂ} (hs : 1 < s.re) : hurwitzSeries s 1 = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hurwitzSeries]
  simp [cpow_neg]

/-- `k` steps of the recursion. -/
noncomputable def hurwitzStep : ℕ → ℂ → ℂ → ℂ
  | 0, s, a => hurwitzSeries s a
  | k + 1, s, a => if s = 0 then 1 / 2 - a
      else riemannZeta s - s * primitive (fun w => hurwitzStep k (s + 1) (1 + w)) (a - 1)

/-- The number of steps to `Re s > 1`. -/
noncomputable def hurwitzDepth (s : ℂ) : ℕ := ⌊2 - s.re⌋₊

theorem one_lt_re_of_depth {s : ℂ} (h : hurwitzDepth s = 0) : 1 < s.re := by
  have := Nat.floor_eq_zero.1 h
  linarith

theorem hurwitzDepth_eq_zero {s : ℂ} (h : 1 < s.re) : hurwitzDepth s = 0 :=
  Nat.floor_eq_zero.2 (by linarith)

theorem hurwitzDepth_add_one {s : ℂ} {k : ℕ} (h : hurwitzDepth s = k + 1) :
    hurwitzDepth (s + 1) = k := by
  rw [hurwitzDepth, show 2 - (s + 1).re = 2 - s.re - 1 by simp only [add_re, one_re]; ring,
    Nat.floor_sub_one]
  exact Nat.sub_eq_of_eq_add h

/-- The Hurwitz zeta function `ζ(s, a)`, for `s ≠ 1` and `Re a > 0`. -/
noncomputable def hurwitz (s a : ℂ) : ℂ := hurwitzStep (hurwitzDepth s) s a

/-- The integral along the segment from `1` of a function holomorphic for `Re > 0`. -/
theorem hasDerivAt_primitive_one_re {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {a | 0 < a.re}) {z : ℂ}
    (hz : 0 < z.re) : HasDerivAt (fun v => primitive (fun w => f (1 + w)) (v - 1)) (f z) z := by
  have h1 := hasDerivAt_primitive_of_segment (f := fun w => f (1 + w)) (z := z - 1)
    ((isOpen_re_pos 0).preimage (by fun_prop : Continuous fun w : ℂ => 1 + w))
    (hf.comp (by fun_prop) fun w hw => hw) fun t ht => by
      simp only [mem_preimage, mem_ofPred_eq, add_re, one_re, re_ofReal_mul, sub_re]
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · nlinarith [mul_pos h hz, ht.2]
  have h2 := h1.comp z ((hasDerivAt_id z).sub_const 1)
  rw [add_sub_cancel, mul_one] at h2
  exact h2

/-- `∂ζ(s, a)/∂a = -s ζ(s + 1, a)`, for `s ≠ 0, 1`. -/
theorem hasDerivAt_hurwitz {s a : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (ha : 0 < a.re) :
    HasDerivAt (hurwitz s) (-s * hurwitz (s + 1) a) a := by
  suffices H : ∀ k : ℕ, ∀ s : ℂ, s ≠ 1 → hurwitzDepth s = k → ∀ a : ℂ, 0 < a.re →
      DifferentiableAt ℂ (hurwitzStep k s) a ∧
        (s ≠ 0 → HasDerivAt (hurwitzStep k s) (-s * hurwitz (s + 1) a) a) from
    (H _ s h1 rfl a ha).2 h0
  clear h0 h1 ha s a
  intro k
  induction k with
  | zero =>
    intro s _ hk a ha
    have hs := one_lt_re_of_depth hk
    have h := hasDerivAt_hurwitzSeries hs ha
    refine ⟨h.differentiableAt, fun _ => ?_⟩
    rw [hurwitz, hurwitzDepth_eq_zero (by simp only [add_re, one_re]; linarith)]
    exact h
  | succ k ih =>
    intro s h1 hk a ha
    by_cases h0 : s = 0
    · subst h0
      refine ⟨?_, fun h => absurd rfl h⟩
      have : hurwitzStep (k + 1) 0 = fun a => 1 / 2 - a := by funext a; simp [hurwitzStep]
      rw [this]
      fun_prop
    have hd := hurwitzDepth_add_one hk
    have hf : DifferentiableOn ℂ (hurwitzStep k (s + 1)) {a | 0 < a.re} := fun b hb =>
      (ih (s + 1) (by simpa using h0) hd b hb).1.differentiableWithinAt
    have h := ((hasDerivAt_primitive_one_re hf ha).const_mul s).const_sub (riemannZeta s)
    have he : hurwitzStep (k + 1) s = fun a => riemannZeta s -
        s * primitive (fun w => hurwitzStep k (s + 1) (1 + w)) (a - 1) := by
      funext a; simp [hurwitzStep, h0]
    rw [he, hurwitz, hd]
    exact ⟨h.differentiableAt, fun _ => h.congr_deriv (by ring)⟩

/-- `ζ(s, 1) = ζ(s)`. -/
theorem hurwitz_one {s : ℂ} (h1 : s ≠ 1) : hurwitz s 1 = riemannZeta s := by
  rw [hurwitz]
  rcases hk : hurwitzDepth s with _ | k
  · exact hurwitzSeries_one (one_lt_re_of_depth hk)
  · by_cases h0 : s = 0
    · subst h0; rw [hurwitzStep, riemannZeta_zero]; norm_num
    · simp [hurwitzStep, h0, primitive]

/-! ### `ζ(2, a) = ψ⁽¹⁾(a)` -/

/-- The terms of `log Γ(1 + a)`, from Euler's limit. -/
noncomputable def gammaTerm (n : ℕ) (a : ℂ) : ℂ :=
  a * (Real.log ((n + 2) / (n + 1)) : ℂ) - log (1 + a / (n + 1))

/-- Their derivatives. -/
noncomputable def gammaTerm' (n : ℕ) (a : ℂ) : ℂ :=
  (Real.log ((n + 2) / (n + 1)) : ℂ) - (n + 1 + a)⁻¹

theorem succ_add_ne_zero {a : ℂ} (ha : 0 < a.re) (n : ℕ) : (n : ℂ) + 1 + a ≠ 0 := by
  simpa using natCast_add_ne_zero ha (n + 1)

theorem hasDerivAt_gammaTerm {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    HasDerivAt (gammaTerm n) (gammaTerm' n a) a := by
  have hn : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  have h0 := succ_add_ne_zero ha n
  have hs : 1 + a / (n + 1) ∈ slitPlane := .inl (by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, add_re, one_re, div_ofReal_re]
    positivity)
  have h1 : HasDerivAt (fun y : ℂ => 1 + y / (n + 1)) (1 / (n + 1)) a :=
    ((hasDerivAt_id' a).div_const ((n : ℂ) + 1)).const_add 1
  refine (((hasDerivAt_id' a).mul_const _).fun_sub (h1.clog hs)).congr_deriv ?_
  rw [gammaTerm', one_mul]
  congr 1
  field_simp

theorem norm_gammaTerm'_le {a : ℂ} {R : ℝ} (ha : 0 < a.re) (hR : ‖a‖ ≤ R) (n : ℕ) :
    ‖gammaTerm' n a‖ ≤ (1 + R) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn' : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  have h0 := succ_add_ne_zero ha n
  have hlog : |Real.log ((n + 2) / (n + 1)) - 1 / (n + 1)| ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (n + 2) / (n + 1) by positivity)
    have e1 : ((n : ℝ) + 2) / (n + 1) - 1 = 1 / (n + 1) := by field_simp; ring
    have e2 : 1 - (((n : ℝ) + 2) / (n + 1))⁻¹ = 1 / (n + 2) := by field_simp; ring
    have e3 : 1 / ((n : ℝ) + 1) - 1 / (n + 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [div_sub_div _ _ hn.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 by positivity]
  have hge : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + a‖ :=
    le_trans (by simp only [add_re, natCast_re, one_re]; linarith) (re_le_norm ((n : ℂ) + 1 + a))
  have e : gammaTerm' n a = ((Real.log ((n + 2) / (n + 1)) - 1 / (n + 1) : ℝ) : ℂ)
      + a / ((n + 1) * (n + 1 + a)) := by
    rw [gammaTerm']; push_cast; field_simp; ring
  have h2 : ‖a / (((n : ℂ) + 1) * (n + 1 + a))‖ ≤ R * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [norm_div, norm_mul, show ‖(n : ℂ) + 1‖ = n + 1 by
      exact_mod_cast Complex.norm_natCast (n + 1), div_eq_mul_one_div]
    have : ((n : ℝ) + 1) ^ 2 ≤ (n + 1) * ‖(n : ℂ) + 1 + a‖ := by rw [sq]; gcongr
    exact mul_le_mul hR (one_div_le_one_div_of_le (by positivity) this) (by positivity)
      ((norm_nonneg a).trans hR)
  rw [e, one_add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_real]
  exact hlog

theorem summable_one_div_succ_sq : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

/-- Euler's product, in terms of the sum. -/
theorem exp_sum_gammaTerm {a : ℂ} (ha : 0 < a.re) (N : ℕ) :
    exp (∑ n ∈ Finset.range N, gammaTerm n a) * ∏ n ∈ Finset.range N, (a + ((n : ℂ) + 1)) =
      exp (a * (Real.log (N + 1) : ℂ)) * N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hn : (N : ℂ) + 1 ≠ 0 := N.cast_add_one_ne_zero
    have h0 := succ_add_ne_zero ha N
    have e1 : 1 + a / ((N : ℂ) + 1) = (N + 1 + a) / (N + 1) := by field_simp
    have h1 : 1 + a / ((N : ℂ) + 1) ≠ 0 := by rw [e1]; exact div_ne_zero h0 hn
    have hl : Real.log (((N + 1 : ℕ) : ℝ) + 1) =
        Real.log (N + 1) + Real.log ((N + 2) / (N + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
      ring
    have hT : exp (gammaTerm N a) * (a + ((N : ℂ) + 1)) =
        exp (a * (Real.log ((N + 2) / (N + 1)) : ℂ)) * (N + 1) := by
      rw [gammaTerm, exp_sub, exp_log h1, e1, add_comm a]
      field_simp
    rw [Finset.sum_range_succ, Finset.prod_range_succ, exp_add, hl, ofReal_add,
      mul_add a (Real.log (N + 1) : ℂ), exp_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    linear_combination (exp (gammaTerm N a) * (a + ((N : ℂ) + 1))) * ih +
      (exp (a * (Real.log (N + 1) : ℂ)) * N.factorial) * hT

/-- The part of the right half-plane where the bounds are uniform. -/
noncomputable def halfBall (R : ℝ) : Set ℂ := {a | 0 < a.re} ∩ Metric.ball 0 R

theorem isOpen_halfBall (R : ℝ) : IsOpen (halfBall R) := (isOpen_re_pos 0).inter Metric.isOpen_ball

theorem preconnected_halfBall (R : ℝ) : IsPreconnected (halfBall R) :=
  ((convex_halfSpace_re_gt 0).inter (convex_ball _ _)).isPreconnected

theorem gammaTerm_bound {a : ℂ} {R : ℝ} (h : a ∈ halfBall R) (n : ℕ) :
    ‖gammaTerm' n a‖ ≤ (1 + R) * (1 / ((n : ℝ) + 1) ^ 2) :=
  norm_gammaTerm'_le h.1 (mem_ball_zero_iff.1 h.2).le n

theorem gammaTerm_one (n : ℕ) : gammaTerm n 1 = 0 := by
  have h : (0 : ℝ) ≤ (n + 2) / (n + 1) := by positivity
  rw [gammaTerm, one_mul, ofReal_log h, sub_eq_zero]
  congr 1
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
  field_simp
  ring

theorem hasSum_gammaTerm {a : ℂ} (ha : 0 < a.re) :
    (Summable fun n => gammaTerm n a) ∧
      HasDerivAt (fun a => ∑' n, gammaTerm n a) (∑' n, gammaTerm' n a) a := by
  have h1 : (1 : ℂ) ∈ halfBall (‖a‖ + 2) :=
    ⟨by simp, by rw [mem_ball_zero_iff, norm_one]; linarith [norm_nonneg a]⟩
  have h2 : a ∈ halfBall (‖a‖ + 2) := ⟨ha, by rw [mem_ball_zero_iff]; linarith⟩
  have hs : Summable fun n => gammaTerm n 1 := by simp [gammaTerm_one, summable_zero]
  have hu := summable_one_div_succ_sq.mul_left (1 + (‖a‖ + 2))
  exact ⟨summable_of_summable_hasDerivAt_of_isPreconnected hu (isOpen_halfBall _)
      (preconnected_halfBall _) (fun n y hy => hasDerivAt_gammaTerm hy.1 n)
      (fun n y hy => gammaTerm_bound hy n) h1 hs h2,
    hasDerivAt_tsum_of_isPreconnected hu (isOpen_halfBall _)
      (preconnected_halfBall _) (fun n y hy => hasDerivAt_gammaTerm hy.1 n)
      (fun n y hy => gammaTerm_bound hy n) h1 hs h2⟩

/-- `a Γ(a) = exp Σ gammaTerm n a`. -/
theorem exp_tsum_gammaTerm {a : ℂ} (ha : 0 < a.re) :
    exp (∑' n, gammaTerm n a) = a * Gamma a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have h1 : Tendsto (fun N => exp (∑ n ∈ Finset.range N, gammaTerm n a)) atTop
      (𝓝 (exp (∑' n, gammaTerm n a))) :=
    (continuous_exp.tendsto _).comp (hasSum_gammaTerm ha).1.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => exp (a * ((Real.log (N + 1) - Real.log N : ℝ) : ℂ))) atTop
      (𝓝 1) := by
    have h' : Tendsto (fun x : ℝ => exp (a * (x : ℂ))) (𝓝 0) (𝓝 1) := by
      have : Continuous fun x : ℝ => exp (a * (x : ℂ)) := by fun_prop
      simpa using this.tendsto 0
    exact h'.comp Real.tendsto_log_nat_add_one_sub_log
  have h3 := h2.mul ((GammaSeq_tendsto_Gamma a).const_mul a)
  rw [one_mul] at h3
  refine tendsto_nhds_unique (h1.congr' ?_) h3
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
  have hP : ∏ n ∈ Finset.range N, (a + ((n : ℂ) + 1)) ≠ 0 := Finset.prod_ne_zero_iff.2
    fun n _ => by rw [add_comm]; exact succ_add_ne_zero ha n
  have h := exp_sum_gammaTerm ha N
  have hpow : (N : ℂ) ^ a = exp (a * (Real.log N : ℂ)) := by
    rw [cpow_def_of_ne_zero hN', ← natCast_log, mul_comm]
  have hprod : ∏ j ∈ Finset.range (N + 1), (a + (j : ℂ)) =
      (∏ n ∈ Finset.range N, (a + ((n : ℂ) + 1))) * a := by
    rw [Finset.prod_range_succ']; simp
  have he := exp_ne_zero (a * (Real.log N : ℂ))
  rw [GammaSeq, hprod, hpow, ofReal_sub, mul_sub, exp_sub, ← mul_left_inj' hP, h]
  field_simp

theorem digamma_eq_tsum {a : ℂ} (ha : 0 < a.re) :
    digamma a = ∑' n, gammaTerm' n a - a⁻¹ := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hr : ∀ m : ℕ, a ≠ -m := slitPlane_subset_gammaRegular (.inl ha)
  have hG := Gamma_ne_zero hr
  have h1 := (hasSum_gammaTerm ha).2.cexp
  have h2 : HasDerivAt (fun a => a * Gamma a) (1 * Gamma a + a * deriv Gamma a) a :=
    (hasDerivAt_id' a).mul (differentiableAt_Gamma a hr).hasDerivAt
  have he : (fun a => exp (∑' n, gammaTerm n a)) =ᶠ[𝓝 a] fun a => a * Gamma a :=
    Filter.mem_of_superset ((isOpen_re_pos 0).mem_nhds ha) fun b hb => exp_tsum_gammaTerm hb
  have h3 := (h2.congr_of_eventuallyEq he).unique h1
  rw [exp_tsum_gammaTerm ha] at h3
  rw [digamma_def, logDeriv_apply]
  field_simp
  linear_combination h3

theorem norm_succ_add_zpow_le {y : ℂ} (hy : 0 < y.re) (n : ℕ) :
    ‖((n : ℂ) + 1 + y) ^ (-2 : ℤ)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  have hge : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + y‖ := le_trans
    (by simp only [add_re, natCast_re, one_re]; linarith) (re_le_norm ((n : ℂ) + 1 + y))
  rw [norm_zpow, zpow_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)

/-- The trigamma series. -/
theorem deriv_digamma_eq {a : ℂ} (ha : 0 < a.re) : deriv digamma a = hurwitzSeries 2 a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hd : HasDerivAt (fun y => ∑' n, gammaTerm' n y) (∑' n : ℕ, ((n : ℂ) + 1 + a) ^ (-2 : ℤ)) a := by
    refine hasDerivAt_tsum_of_isPreconnected summable_one_div_succ_sq (isOpen_re_pos 0)
      (preconnected_re_pos 0) (fun n y hy => ?_) (fun n y hy => norm_succ_add_zpow_le hy n)
      (y₀ := a) ha ?_ ha
    · have h0 := succ_add_ne_zero hy n
      refine ((((hasDerivAt_id' y).const_add ((n : ℂ) + 1)).fun_inv h0).const_sub _).congr_deriv ?_
      rw [zpow_neg, neg_div, neg_neg, one_div]
      rfl
    · exact .of_norm_bounded (summable_one_div_succ_sq.mul_left (1 + ‖a‖)) fun n =>
        norm_gammaTerm'_le ha le_rfl n
  have he : digamma =ᶠ[𝓝 a] fun y => ∑' n, gammaTerm' n y - y⁻¹ :=
    Filter.mem_of_superset ((isOpen_re_pos 0).mem_nhds ha) fun b hb => digamma_eq_tsum hb
  have hp : ∀ z : ℂ, z ^ (-2 : ℂ) = z ^ (-2 : ℤ) := fun z => by
    rw [← cpow_intCast]; norm_num
  rw [he.deriv_eq, (hd.fun_sub (hasDerivAt_inv ha0)).deriv, hurwitzSeries]
  simp only [hp]
  rw [Summable.tsum_eq_zero_add (f := fun n : ℕ => ((n : ℂ) + a) ^ (-2 : ℤ))]
  · push_cast
    rw [zero_add, sub_neg_eq_add, add_comm, zpow_neg]
    rfl
  · refine (summable_nat_add_iff 1).1 (.of_norm_bounded summable_one_div_succ_sq fun n => ?_)
    push_cast
    exact norm_succ_add_zpow_le ha n

/-- `ζ(2, a) = ψ⁽¹⁾(a)`. -/
theorem hurwitz_two {a : ℂ} (ha : 0 < a.re) : hurwitz 2 a = complexPolyGamma 1 a := by
  have h := complexPolyGamma_natCast 1 a
  rw [Nat.cast_one, iteratedDeriv_one, deriv_digamma_eq ha] at h
  rw [hurwitz, hurwitzDepth_eq_zero (by norm_num), h]
  rfl

/-! ### Over ℝ -/

/-- `ζ(s, x)` for real `s` and `x > 0`. -/
noncomputable def realHurwitz (s x : ℝ) : ℝ := (hurwitz s x).re

theorem im_riemannZeta (s : ℝ) : (riemannZeta s).im = 0 := by
  rw [← conj_eq_iff_im, ← riemannZeta_conj, conj_ofReal]

theorem im_hurwitzStep (k : ℕ) {s x : ℝ} (hx : 0 < x) : (hurwitzStep k s x).im = 0 := by
  induction k generalizing s x with
  | zero =>
    have h : ∀ n : ℕ, ((n : ℂ) + x) ^ (-(s : ℂ)) = (((n + x : ℝ) ^ (-s) : ℝ) : ℂ) := fun n => by
      rw [ofReal_cpow (by positivity)]; push_cast; rfl
    rw [hurwitzStep, hurwitzSeries, tsum_congr h, ← ofReal_tsum, ofReal_im]
  | succ k ih =>
    rw [hurwitzStep]
    split_ifs with h0
    · simp
    · have h1 : ∀ y : ℝ, 0 < y → (hurwitzStep k ((s : ℂ) + 1) y).im = 0 := fun y hy => by
        have := ih (s := s + 1) hy
        push_cast at this
        exact this
      rw [sub_im, im_riemannZeta, im_ofReal_mul, im_primitive_one h1 hx, mul_zero, sub_zero]

/-- The complex function extends the real one. -/
theorem hurwitz_ofReal {s x : ℝ} (hx : 0 < x) : hurwitz s x = realHurwitz s x :=
  Complex.ext rfl (by rw [ofReal_im]; exact im_hurwitzStep _ hx)

theorem hasDerivAt_realHurwitz {s x : ℝ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hx : 0 < x) :
    HasDerivAt (realHurwitz s) (-s * realHurwitz (s + 1) x) x := by
  have h := (hasDerivAt_hurwitz (s := s) (a := x) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (by simpa using hx)).real_of_complex
  refine h.congr_deriv ?_
  rw [← ofReal_neg, re_ofReal_mul, realHurwitz]
  push_cast
  rfl

/-- `ζ(2, x) = ψ⁽¹⁾(x)` over ℝ. -/
theorem realHurwitz_two {x : ℝ} (hx : 0 < x) : realHurwitz 2 x = realPolyGamma 1 x := by
  have h := hurwitz_two (a := x) (by simpa using hx)
  rw [realHurwitz, realPolyGamma, ofReal_ofNat, ofReal_one, h]

end OSR.Toolkit
