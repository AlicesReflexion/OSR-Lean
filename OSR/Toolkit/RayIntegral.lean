module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# The solution of `z F' + B F = B f` that is regular at `0`

For `Re B > 0` it is `F z = B ∫₀¹ t^(B-1) f(t z) dt`.  For the other `B`, except `0, -1, -2, …`, one
integrates by parts: `F z = f z - z/(B+1) F₁ z`, where `F₁` belongs to `f'` and `B + 1`.

With `f w = (1 - w)^(-A)` this is `₂F₁(A, B; B+1; z)`, and with a product of two such powers it is
Appell's `F₁` with third parameter `B + 1`.
-/

namespace OSR.Toolkit

open MeasureTheory Filter Topology Set

/-- `rayIntegral` after `N` integrations by parts. -/
noncomputable def rayIntegralAux : ℕ → ℂ → (ℂ → ℂ) → ℂ → ℂ
  | 0, B, f, z => B * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (B - 1) * f (t * z)
  | N + 1, B, f, z => f z - z / (B + 1) * rayIntegralAux N (B + 1) (deriv f) z

/-- `B ∫₀¹ t^(B-1) f(t z) dt`, continued to `Re B ≤ 0`. -/
noncomputable def rayIntegral (B : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  rayIntegralAux ⌈1 - B.re⌉₊ B f z

theorem intervalIntegrable_ray {B : ℂ} (hB : 0 < B.re) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc 0 1)) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (B - 1) * g t) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_cpow' (by simpa using hB)).mul_continuousOn
    (by rwa [uIcc_of_le zero_le_one])

theorem rayIntegralAux_zero_deriv {B z : ℂ} (hB : 0 < B.re) {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hz : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U) :
    ∃ F', HasDerivAt (rayIntegralAux 0 B f) F' z ∧
      z * F' + B * rayIntegralAux 0 B f z = B * f z := by
  have hf' : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  -- a neighbourhood of `z` whose rays stay in `U`, with a bound for `f'`
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      (t : ℂ) * w ∈ U ∧ ‖deriv f (t * w)‖ ≤ M := by
    have hK : IsCompact ((fun t : ℝ => (t : ℂ) * z) '' Icc 0 1) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
      (hf'.continuousOn.mono (by rintro _ ⟨t, ht, rfl⟩; exact hz t ht))
    refine ⟨M + 1, ?_⟩
    have hO : IsOpen (U ∩ deriv f ⁻¹' Metric.ball 0 (M + 1)) :=
      hf'.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
    have h := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := z) (K := Icc (0 : ℝ) 1)
      (P := fun w t => (t : ℂ) * w ∈ U ∩ deriv f ⁻¹' Metric.ball 0 (M + 1)) fun t ht => by
        refine ContinuousAt.preimage_mem_nhds (f := fun p : ℂ × ℝ => (p.2 : ℂ) * p.1)
          (by fun_prop) (hO.mem_nhds ⟨hz t ht, ?_⟩)
        simpa using (hM _ ⟨t, ht, rfl⟩).trans_lt (lt_add_one M)
    refine h.mono fun w hw t ht => ?_
    obtain ⟨h1, h2⟩ := hw t ht
    exact ⟨h1, by simpa using (mem_ball_zero_iff.1 h2).le⟩
  have hc : ∀ g : ℂ → ℂ, ContinuousOn g U → ∀ w, (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ U) →
      ContinuousOn (fun t : ℝ => g (t * w)) (Icc 0 1) := fun g hg w hw =>
    hg.comp (by fun_prop) hw
  have hi : ∀ g : ℂ → ℂ, ContinuousOn g U → ∀ w, (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ U) →
      IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (B - 1) * g (t * w)) volume 0 1 := fun g hg w hw =>
    intervalIntegrable_ray hB (hc g hg w hw)
  have hi' : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (B - 1) * (t * deriv f (t * z)))
      volume 0 1 :=
    intervalIntegrable_ray hB (Continuous.continuousOn (by fun_prop) |>.mul
      (hc _ hf'.continuousOn z hz))
  obtain ⟨ε, hε, hεM⟩ := Metric.eventually_nhds_iff_ball.1 hM
  have hsub : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := .of_forall fun t ht => by
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (t : ℝ) => (t : ℂ) ^ (B - 1) * f (t * w))
    (F' := fun w (t : ℝ) => (t : ℂ) ^ (B - 1) * (t * deriv f (t * w)))
    (bound := fun t => ‖(t : ℂ) ^ (B - 1)‖ * M) (Metric.ball_mem_nhds z hε)
    (hM.mono fun w hw => ((hi f hf.continuousOn w fun t ht => (hw t ht).1).def').aestronglyMeasurable)
    (hi f hf.continuousOn z hz) hi'.def'.aestronglyMeasurable
    (hsub.mono fun t ht htI w hw => by
      have h1 := (hεM w hw t (ht htI)).2
      have h2 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (ht htI).1]; exact (ht htI).2
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans (one_mul M).le) (norm_nonneg _))
    ((intervalIntegral.intervalIntegrable_cpow' (by simpa using hB)).norm.mul_const M)
    (hsub.mono fun t ht htI w hw => by
      have h1 := (hf.hasDerivAt (hU.mem_nhds (hεM w hw t (ht htI)).1))
      have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) * w) t w := by
        simpa using (hasDerivAt_id w).const_mul (t : ℂ)
      exact ((h1.comp w h2).const_mul _).congr_deriv (by ring))).2
  refine ⟨_, hD.const_mul B, ?_⟩
  -- integrate `(t^B f(t z))'`
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1) zero_le_one
    (f := fun t : ℝ => (t : ℂ) ^ B * f (t * z))
    (f' := fun t : ℝ => B * ((t : ℂ) ^ (B - 1) * f (t * z)) +
      z * ((t : ℂ) ^ (B - 1) * (t * deriv f (t * z)))) ?_ ?_
    (((hi f hf.continuousOn z hz).const_mul B).add (hi'.const_mul z))
  · rw [intervalIntegral.integral_add ((hi f hf.continuousOn z hz).const_mul B) (hi'.const_mul z),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, Complex.ofReal_zero,
      Complex.zero_cpow hB0, zero_mul, sub_zero] at key
    simp only [rayIntegralAux]
    linear_combination B * key
  · exact ((Complex.continuous_ofReal_cpow_const hB).continuousOn).mul (hc f hf.continuousOn z hz)
  · intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ B) (B * (t : ℂ) ^ (B - 1)) t := by
      have := (hasDerivAt_id (t : ℂ)).cpow_const (c := B) (Or.inl (by simpa using ht.1))
      simpa using this.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => f (t * z)) (deriv f (t * z) * z) t := by
      have h3 := hf.hasDerivAt (hU.mem_nhds (hz t (Ioo_subset_Icc_self ht)))
      have h4 : HasDerivAt (fun s : ℂ => s * z) z (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const z
      exact (h3.comp (t : ℂ) h4).comp_ofReal
    refine (h1.mul h2).congr_deriv ?_
    have h5 : (t : ℂ) ^ B = (t : ℂ) ^ (B - 1) * t := by
      conv_lhs => rw [← sub_add_cancel B 1,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.1.ne'), Complex.cpow_one]
    rw [h5]
    ring

theorem rayIntegralAux_deriv (N : ℕ) : ∀ {B z : ℂ}, 0 < B.re + N → (∀ m : ℕ, B ≠ -m) →
    ∀ {f : ℂ → ℂ} {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ f U →
    (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U) →
    ∃ F', HasDerivAt (rayIntegralAux N B f) F' z ∧
      z * F' + B * rayIntegralAux N B f z = B * f z := by
  induction N with
  | zero =>
    intro B z hB _ f U hU hf hz
    exact rayIntegralAux_zero_deriv (by simpa using hB) hU hf hz
  | succ N ih =>
    intro B z hB hB' f U hU hf hz
    have hB1 : ∀ m : ℕ, B + 1 ≠ -m := fun m h => hB' (m + 1) (by
      push_cast; linear_combination h)
    obtain ⟨F', h1, h2⟩ := ih (B := B + 1) (z := z) (by
      simp only [Complex.add_re, Complex.one_re]; push_cast at hB; linarith) hB1 hU (hf.deriv hU) hz
    have h3 : HasDerivAt f (deriv f z) z :=
      hf.hasDerivAt (hU.mem_nhds (by simpa using hz 1 (by simp)))
    have h0 : B + 1 ≠ 0 := by simpa using hB1 0
    refine ⟨_, h3.sub (((hasDerivAt_id z).div_const (B + 1)).mul h1), ?_⟩
    simp only [rayIntegralAux, id]
    field_simp
    linear_combination (-z) * h2

/-- `F = rayIntegral B f` solves `z F' + B F = B f`, wherever `f` is holomorphic near the segment
`[0, z]`. -/
theorem rayIntegral_deriv {B z : ℂ} (hB : ∀ m : ℕ, B ≠ -m) {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hz : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ U) :
    ∃ F', HasDerivAt (rayIntegral B f) F' z ∧ z * F' + B * rayIntegral B f z = B * f z :=
  rayIntegralAux_deriv _ (by linarith [Nat.le_ceil (1 - B.re)]) hB hU hf hz

/-- `rayIntegral` is real for real `B` and `z` and a function that is real on the segment. -/
theorem rayIntegralAux_conj (N : ℕ) : ∀ {B : ℂ} {x : ℝ}, 0 < B.re + N → B.im = 0 →
    ∀ {f : ℂ → ℂ} {U : Set ℂ}, IsOpen U → DifferentiableOn ℂ f U →
    (∀ y : ℝ, (y : ℂ) ∈ U → (f y).im = 0) → (∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * x ∈ U) →
    (rayIntegralAux N B f x).im = 0 := by
  induction N with
  | zero =>
    intro B x hB hBi f U hU hf hr hz
    have e : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) ^ (B - 1) * f (t * x) =
        ((t ^ (B.re - 1) * (f (t * x)).re : ℝ) : ℂ) := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : f (t * x) = ((f (t * x)).re : ℂ) := by
        apply Complex.ext <;> simp
        have := hr (t * x) (by push_cast; exact hz t ht)
        push_cast at this
        exact this
      have h2 : B - 1 = ((B.re - 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hBi]
      rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_re]
    rw [rayIntegralAux, intervalIntegral.integral_congr e, intervalIntegral.integral_ofReal]
    simp [hBi]
  | succ N ih =>
    intro B x hB hBi f U hU hf hr hz
    have hr' : ∀ y : ℝ, (y : ℂ) ∈ U → (deriv f y).im = 0 := fun y hy => by
      have h1 := (hf.hasDerivAt (hU.mem_nhds hy)).comp_ofReal
      have h2 : HasDerivAt (fun s : ℝ => (f s).im) (deriv f y).im y :=
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h1)
      have h3 : (fun s : ℝ => (f s).im) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(Complex.continuous_ofReal.continuousAt (x := y)).preimage_mem_nhds
          (hU.mem_nhds hy)] with s hs using hr s hs
      exact h2.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h3)
    have h := ih (B := B + 1) (x := x) (by
      simp only [Complex.add_re, Complex.one_re]; push_cast at hB; linarith) (by simp [hBi]) hU
      (hf.deriv hU) hr' hz
    have h1 : B + 1 = ((B.re + 1 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hBi]
    have h2 : (f x).im = 0 := hr x (by simpa using hz 1 (by simp))
    have h3 : (x : ℂ) / (B + 1) = ((x / (B.re + 1) : ℝ) : ℂ) := by rw [h1]; push_cast; rfl
    rw [rayIntegralAux, h3, Complex.sub_im, Complex.im_ofReal_mul, h, h2]
    simp

theorem rayIntegral_im {B x : ℝ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hr : ∀ y : ℝ, (y : ℂ) ∈ U → (f y).im = 0)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * x ∈ U) : (rayIntegral B f x).im = 0 :=
  rayIntegralAux_conj _ (by simpa using by linarith [Nat.le_ceil (1 - B)]) (by simp) hU hf hr hz

end OSR.Toolkit
