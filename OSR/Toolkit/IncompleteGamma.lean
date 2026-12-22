module

public import OSR.Toolkit.SegmentPrimitive
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# The upper incomplete gamma function

`Γ(a, z) = ∫_1^∞ t^(a-1) e⁻ᵗ dt - ∫_1^z t^(a-1) e⁻ᵗ dt`, with the second integral along the segment
from `1` to `z`.  The first integral converges for every `a`, and the segment stays in the slit
plane if `z` does, so the formula needs no condition on `a`.  If `a` is a positive integer, the
integrand is entire and the formula holds for every `z`.

For `z` in `GammaDomain a`, `hasDerivAt_complexIncompleteGamma` is the derivative
`-z^(a-1) e⁻ᶻ` and `complexIncompleteGamma_add_one` is `Γ(a+1, z) = a Γ(a, z) + z^a e⁻ᶻ`
(DLMF 8.8.2).  The real function has the same formula, and its facts follow from the complex ones.
-/

namespace OSR.Toolkit

open OSR.ThirdParty.LeanDLMF MeasureTheory Filter Topology Set

/-- `t^(a-1) e⁻ᵗ`. -/
noncomputable def gammaIntegrand (a w : ℂ) : ℂ := w ^ (a - 1) * Complex.exp (-w)

/-- `∫_1^∞ t^(a-1) e⁻ᵗ dt`. -/
noncomputable def gammaTail (a : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), gammaIntegrand a t

/-- `Γ(a, z)` over ℂ. -/
noncomputable def complexIncompleteGamma (a z : ℂ) : ℂ :=
  gammaTail a - primitive (fun w => gammaIntegrand a (1 + w)) (z - 1)

/-- Where `Γ(a, ·)` is holomorphic: off `(-∞, 0]`, and everywhere if `a` is a positive integer. -/
def GammaDomain (a : ℂ) : Set ℂ := {z | z ∈ Complex.slitPlane ∨ ∃ n : ℕ, a = n + 1}

/-- A power `w^c` for `w` off `(-∞, 0]`, or with a natural exponent. -/
theorem hasDerivAt_cpow_of_nat {c w : ℂ} (h : w ∈ Complex.slitPlane ∨ ∃ n : ℕ, c = n + 1) :
    HasDerivAt (fun v : ℂ => v ^ c) (c * w ^ (c - 1)) w := by
  rcases h with h | ⟨n, rfl⟩
  · simpa using (hasDerivAt_id w).cpow_const (c := c) h
  · have := hasDerivAt_pow (n + 1) w
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    refine (this.congr_deriv (by push_cast; simp)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    exact_mod_cast Complex.cpow_natCast v (n + 1)

theorem hasDerivAt_cpow_mul_exp {a w : ℂ} (h : w ∈ GammaDomain a) :
    HasDerivAt (fun v : ℂ => v ^ a * Complex.exp (-v))
      (a * gammaIntegrand a w - gammaIntegrand (a + 1) w) w := by
  refine ((hasDerivAt_cpow_of_nat h).mul ((hasDerivAt_neg w).cexp)).congr_deriv ?_
  simp only [gammaIntegrand, add_sub_cancel_right]
  ring

/-- The integrand is holomorphic on an open set that contains the segment from `1` to `z`. -/
theorem gammaIntegrand_segment {a z : ℂ} (h : z ∈ GammaDomain a) :
    ∃ U : Set ℂ, IsOpen U ∧ (∀ w ∈ U, w ∈ GammaDomain a) ∧
      DifferentiableOn ℂ (gammaIntegrand a) U ∧ ∀ t ∈ Icc (0 : ℝ) 1, 1 + (t : ℂ) * (z - 1) ∈ U := by
  have he : Differentiable ℂ fun w : ℂ => Complex.exp (-w) := by fun_prop
  rcases h with h | ⟨n, rfl⟩
  · refine ⟨Complex.slitPlane, Complex.isOpen_slitPlane, fun w hw => Or.inl hw, fun w hw => ?_,
      fun t ht => ?_⟩
    · exact ((hasDerivAt_cpow_of_nat (Or.inl hw)).differentiableAt.mul
        (he w)).differentiableWithinAt
    · simpa [Complex.real_smul] using
        Complex.starConvex_one_slitPlane.add_smul_sub_mem h ht.1 ht.2
  · refine ⟨univ, isOpen_univ, fun w _ => Or.inr ⟨n, rfl⟩, ?_, fun _ _ => trivial⟩
    have : gammaIntegrand (n + 1) = fun w : ℂ => w ^ n * Complex.exp (-w) := by
      funext w; simp [gammaIntegrand]
    rw [this]
    fun_prop

theorem isOpen_gammaDomain (a : ℂ) : IsOpen (GammaDomain a) := by
  by_cases h : ∃ n : ℕ, a = n + 1
  · simp [GammaDomain, h]
  · simpa [GammaDomain, h] using Complex.isOpen_slitPlane

theorem gammaDomain_add_one {a z : ℂ} (h : z ∈ GammaDomain a) : z ∈ GammaDomain (a + 1) :=
  h.imp id fun ⟨n, hn⟩ => ⟨n + 1, by rw [hn]; push_cast; ring⟩

/-- The derivative of `Γ(a, z)`. -/
theorem hasDerivAt_complexIncompleteGamma {a z : ℂ} (h : z ∈ GammaDomain a) :
    HasDerivAt (complexIncompleteGamma a) (-(z ^ (a - 1) * Complex.exp (-z))) z := by
  obtain ⟨U, hU, -, hf, hs⟩ := gammaIntegrand_segment h
  have hV : IsOpen ((fun w : ℂ => 1 + w) ⁻¹' U) := hU.preimage (by fun_prop)
  have hd : DifferentiableOn ℂ (fun w => gammaIntegrand a (1 + w)) ((fun w : ℂ => 1 + w) ⁻¹' U) :=
    hf.comp (by fun_prop) fun w hw => hw
  have h1 := hasDerivAt_primitive_of_segment hV hd (z := z - 1) hs
  have h2 := (h1.comp z ((hasDerivAt_id z).sub_const 1)).const_sub (gammaTail a)
  exact h2.congr_deriv (by simp [gammaIntegrand])

theorem integrableOn_gammaIntegrand (a : ℂ) :
    IntegrableOn (fun t : ℝ => gammaIntegrand a t) (Ioi 1) := by
  have hc : ContinuousOn (fun t : ℝ => gammaIntegrand a t) (Ici 1) := fun t ht => by
    have h0 : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using zero_lt_one.trans_le ht)
    have : ContinuousAt (gammaIntegrand a) (t : ℂ) :=
      ((hasDerivAt_cpow_of_nat (Or.inl h0)).continuousAt.mul (by fun_prop))
    exact (this.comp (f := fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hr : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a.re - 1)) (Ioi 1) :=
    integrable_of_isBigO_exp_neg (b := 1 / 2) (by norm_num)
      (ContinuousOn.mul (by fun_prop) fun t ht => ContinuousAt.continuousWithinAt
        (Real.continuousAt_rpow_const _ _ (Or.inl (zero_lt_one.trans_le ht).ne')))
      (Real.Gamma_integrand_isLittleO _).isBigO
  refine hr.mono' ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => le_of_eq ?_)
  rw [gammaIntegrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht),
    Complex.norm_exp, mul_comm]
  simp

theorem gammaTail_add_one (a : ℂ) : gammaTail (a + 1) = a * gammaTail a + Complex.exp (-1) := by
  have hd : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ a * Complex.exp (-t))
      (a * gammaIntegrand a t - gammaIntegrand (a + 1) t) t := fun t ht =>
    (hasDerivAt_cpow_mul_exp (Or.inl (Or.inl (by simpa using zero_lt_one.trans_le ht)))).comp_ofReal
  have h1 := (integrableOn_gammaIntegrand a).const_mul a
  have h2 := integrableOn_gammaIntegrand (a + 1)
  have hl : Tendsto (fun t : ℝ => (t : ℂ) ^ a * Complex.exp (-t)) atTop (𝓝 0) := by
    have hz : Tendsto (fun t : ℝ => Real.exp (-(1 / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    refine squeeze_zero_norm' ?_ ((Real.Gamma_integrand_isLittleO a.re).trans_tendsto hz)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, mul_comm]
    simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (h1.sub h2) hl
  rw [integral_sub h1 h2, integral_const_mul] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, zero_sub] at h
  rw [gammaTail, gammaTail]
  linear_combination -h

/-- `Γ(a+1, z) = a Γ(a, z) + z^a e⁻ᶻ`. -/
theorem complexIncompleteGamma_add_one {a z : ℂ} (h : z ∈ GammaDomain a) :
    complexIncompleteGamma (a + 1) z =
      a * complexIncompleteGamma a z + z ^ a * Complex.exp (-z) := by
  obtain ⟨U, -, hD, hf, hs⟩ := gammaIntegrand_segment h
  obtain ⟨U', -, -, hf', hs'⟩ := gammaIntegrand_segment (gammaDomain_add_one h)
  have hi : ∀ {b : ℂ} {V : Set ℂ}, DifferentiableOn ℂ (gammaIntegrand b) V →
      (∀ t ∈ Icc (0 : ℝ) 1, 1 + (t : ℂ) * (z - 1) ∈ V) →
      IntervalIntegrable (fun t : ℝ => gammaIntegrand b (1 + t * (z - 1))) volume 0 1 := by
    intro b V hb hV
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hb.continuousOn.comp (by fun_prop) hV
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => (1 + (t : ℂ) * (z - 1)) ^ a * Complex.exp (-(1 + (t : ℂ) * (z - 1))))
      ((z - 1) * (a * gammaIntegrand a (1 + t * (z - 1)) -
        gammaIntegrand (a + 1) (1 + t * (z - 1)))) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := hasDerivAt_cpow_mul_exp (hD _ (hs t ht))
    have h2 : HasDerivAt (fun t : ℂ => 1 + t * (z - 1)) (z - 1) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (z - 1)).const_add 1
    simpa [mul_comm] using (h1.comp (t : ℂ) h2).comp_ofReal
  have hI := hi hf hs
  have hI' := hi hf' hs'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((hI.const_mul a).sub hI').const_mul (z - 1))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI.const_mul a) hI', intervalIntegral.integral_const_mul] at h
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
    Complex.one_cpow, add_sub_cancel] at h
  rw [complexIncompleteGamma, complexIncompleteGamma, primitive, primitive, gammaTail_add_one]
  linear_combination h

/-! ### Over ℝ -/

/-- `Γ(a, x)` over ℝ. -/
noncomputable def realIncompleteGamma (a x : ℝ) : ℝ :=
  (∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-t)) - ∫ t in (1 : ℝ)..x, t ^ (a - 1) * Real.exp (-t)

/-- Where `Γ(a, x)` is real and smooth: `x > 0`, or any `x` if `a` is a positive integer. -/
def RealGammaDomain (a : ℝ) : Set ℝ := {x | 0 < x ∨ ∃ n : ℕ, a = n + 1}

theorem realGammaDomain_ofReal {a x : ℝ} (h : x ∈ RealGammaDomain a) : (x : ℂ) ∈ GammaDomain a :=
  h.imp (fun h => Or.inl (by simpa using h)) fun ⟨n, hn⟩ => ⟨n, by rw [hn]; push_cast; rfl⟩

theorem isOpen_realGammaDomain (a : ℝ) : IsOpen (RealGammaDomain a) := by
  by_cases h : ∃ n : ℕ, a = n + 1
  · simp [RealGammaDomain, h]
  · simp only [RealGammaDomain, h, or_false]
    exact isOpen_Ioi

theorem realGammaDomain_add_one {a x : ℝ} (h : x ∈ RealGammaDomain a) :
    x ∈ RealGammaDomain (a + 1) :=
  h.imp id fun ⟨n, hn⟩ => ⟨n + 1, by rw [hn]; push_cast; ring⟩

/-- A power `x^c` with `x > 0` or a natural exponent. -/
theorem ofReal_rpow_of_nat {c x : ℝ} (h : 0 < x ∨ ∃ n : ℕ, c = n) :
    ((x ^ c : ℝ) : ℂ) = (x : ℂ) ^ (c : ℂ) := by
  rcases h with h | ⟨n, rfl⟩
  · exact Complex.ofReal_cpow h.le c
  · rw [Real.rpow_natCast]
    push_cast
    rw [Complex.cpow_natCast]

theorem gammaIntegrand_ofReal {a t : ℝ} (h : t ∈ RealGammaDomain a) :
    gammaIntegrand a t = (t ^ (a - 1) * Real.exp (-t) : ℝ) := by
  rw [gammaIntegrand, Complex.ofReal_mul,
    ofReal_rpow_of_nat (h.imp id fun ⟨n, hn⟩ => ⟨n, by rw [hn]; ring⟩)]
  push_cast
  rfl

/-- The complex function extends the real one. -/
theorem complexIncompleteGamma_ofReal {a x : ℝ} (h : x ∈ RealGammaDomain a) :
    complexIncompleteGamma a x = realIncompleteGamma a x := by
  have h1 : gammaTail a = ((∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ) := by
    rw [gammaTail, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      gammaIntegrand_ofReal (Or.inl (zero_lt_one.trans ht))
  have h2 : primitive (fun w => gammaIntegrand a (1 + w)) (x - 1 : ℂ) =
      ((∫ t in (1 : ℝ)..x, t ^ (a - 1) * Real.exp (-t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, primitive_ofReal,
      ← intervalIntegral.integral_ofReal]
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := x - 1)
      (fun t : ℝ => gammaIntegrand a t) 1
    rw [add_zero, add_sub_cancel] at this
    push_cast at this ⊢
    rw [this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ RealGammaDomain a := h.imp (fun hx => ?_) id
    · simpa using gammaIntegrand_ofReal ht'
    · rcases le_total 1 x with h1 | h1
      · rw [uIcc_of_le h1] at ht; exact zero_lt_one.trans_le ht.1
      · rw [uIcc_of_ge h1] at ht; exact hx.trans_le ht.1
  rw [complexIncompleteGamma, realIncompleteGamma, h1, h2, Complex.ofReal_sub]

/-- The derivative of `Γ(a, x)` over ℝ. -/
theorem hasDerivAt_realIncompleteGamma {a x : ℝ} (h : x ∈ RealGammaDomain a) :
    HasDerivAt (realIncompleteGamma a) (-(x ^ (a - 1) * Real.exp (-x))) x := by
  have h1 := (hasDerivAt_complexIncompleteGamma (realGammaDomain_ofReal h)).real_of_complex
  have h2 := gammaIntegrand_ofReal h
  rw [gammaIntegrand] at h2
  rw [h2, ← Complex.ofReal_neg, Complex.ofReal_re] at h1
  refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem
    ((isOpen_realGammaDomain a).mem_nhds h) fun y hy => ?_)
  change _ = (complexIncompleteGamma a y).re
  rw [complexIncompleteGamma_ofReal hy, Complex.ofReal_re]

/-- `Γ(a+1, x) = a Γ(a, x) + x^a e⁻ˣ` over ℝ. -/
theorem realIncompleteGamma_add_one {a x : ℝ} (h : x ∈ RealGammaDomain a) :
    realIncompleteGamma (a + 1) x = a * realIncompleteGamma a x + x ^ a * Real.exp (-x) := by
  have h1 := complexIncompleteGamma_add_one (realGammaDomain_ofReal h)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add,
    complexIncompleteGamma_ofReal (realGammaDomain_add_one h), complexIncompleteGamma_ofReal h,
    ← ofReal_rpow_of_nat (h.imp id fun ⟨n, hn⟩ => ⟨n + 1, by rw [hn]; push_cast; rfl⟩)] at h1
  exact_mod_cast h1

end OSR.Toolkit
