module

public import OSR.Toolkit.SegmentPrimitive
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

@[expose] public section

/-!
# The logarithmic gamma function and the polygamma functions of integer order

`ψ⁽ⁿ⁾` for `n ≥ 0` is the `n`-th derivative of the digamma function `Γ'/Γ`, holomorphic off the
poles `0, -1, -2, …`.  `ψ⁽⁻¹⁾` is the logarithmic gamma function, the antiderivative of the digamma
function on the slit plane that vanishes at `1`; it is holomorphic there, unlike `log (Γ z)`.
`ψ⁽⁻ᵏ⁻¹⁾(z) = ∫_0^z ψ⁽⁻ᵏ⁾` for `k ≥ 1`, taken as `∫_0^1 + ∫_1^z`, the second along a segment, which stays in
the slit plane.

`hasDerivAt_complexPolyGamma` is `(ψ⁽ⁿ⁾)' = ψ⁽ⁿ⁺¹⁾` for every integer `n`.  On the real domain the values
are real (`complexPolyGamma_ofReal`), which gives the facts over ℝ.
-/

namespace OSR.Toolkit

open OSR.ThirdParty.LeanDLMF Filter Topology Set

/-- `ψ⁽⁻ᵏ⁻¹⁾`: the logarithmic gamma function for `k = 0`, then repeated integrals from `0`. -/
noncomputable def negPolyGamma : ℕ → ℂ → ℂ
  | 0 => fun z => primitive (fun w => Complex.digamma (1 + w)) (z - 1)
  | k + 1 => fun z => (∫ t : ℝ in 0..1, negPolyGamma k t) +
      primitive (fun w => negPolyGamma k (1 + w)) (z - 1)

/-- Off the poles of the gamma function. -/
def gammaRegular : Set ℂ := {z | ∀ m : ℕ, z ≠ -m}

theorem isOpen_gammaRegular : IsOpen gammaRegular := by
  have h : gammaRegular = (range fun m : ℕ => (-(m : ℂ)))ᶜ := by
    ext z
    simp [gammaRegular, eq_comm]
  rw [h]
  refine IsClosed.isOpen_compl (self := ?_)
  have hc : IsClosedEmbedding fun m : ℕ => (-(m : ℂ)) := by
    have := (Homeomorph.neg ℂ).isClosedEmbedding.comp
      (Complex.isometry_ofReal.isClosedEmbedding.comp Nat.isClosedEmbedding_coe_real)
    exact this
  exact hc.isClosed_range

theorem slitPlane_subset_gammaRegular : Complex.slitPlane ⊆ gammaRegular := fun z hz m hm => by
  rw [hm] at hz
  rcases hz with h | h
  · simp only [Complex.neg_re, Complex.natCast_re] at h
    linarith [m.cast_nonneg (α := ℝ)]
  · simp at h

theorem differentiableOn_digamma : DifferentiableOn ℂ Complex.digamma gammaRegular := by
  have h1 : DifferentiableOn ℂ Complex.Gamma gammaRegular := fun z hz =>
    (Complex.differentiableAt_Gamma z hz).differentiableWithinAt
  exact (h1.deriv isOpen_gammaRegular).div h1 fun z hz => Complex.Gamma_ne_zero hz

theorem differentiableOn_iteratedDeriv_digamma (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k Complex.digamma) gammaRegular := by
  induction k with
  | zero => simpa using differentiableOn_digamma
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_gammaRegular

theorem hasDerivAt_iteratedDeriv_digamma (k : ℕ) {z : ℂ} (hz : z ∈ gammaRegular) :
    HasDerivAt (iteratedDeriv k Complex.digamma) (iteratedDeriv (k + 1) Complex.digamma z) z := by
  rw [iteratedDeriv_succ]
  exact ((differentiableOn_iteratedDeriv_digamma k).differentiableAt
    (isOpen_gammaRegular.mem_nhds hz)).hasDerivAt

/-- The integral along the segment from `1` of a function holomorphic on the slit plane. -/
theorem hasDerivAt_primitive_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Complex.slitPlane) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun v => primitive (fun w => f (1 + w)) (v - 1)) (f z) z := by
  have h1 := hasDerivAt_primitive_of_segment (f := fun w => f (1 + w)) (z := z - 1)
    (Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => 1 + w))
    (hf.comp (by fun_prop) fun w hw => hw) fun t ht => by
      simpa [Complex.real_smul] using
        Complex.starConvex_one_slitPlane.add_smul_sub_mem hz ht.1 ht.2
  have h2 := h1.comp z ((hasDerivAt_id z).sub_const 1)
  rw [add_sub_cancel, mul_one] at h2
  exact h2

theorem hasDerivAt_negPolyGamma_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (negPolyGamma 0) (Complex.digamma z) z :=
  hasDerivAt_primitive_one (differentiableOn_digamma.mono slitPlane_subset_gammaRegular) hz

theorem differentiableOn_negPolyGamma (k : ℕ) :
    DifferentiableOn ℂ (negPolyGamma k) Complex.slitPlane := by
  induction k with
  | zero => exact fun z hz => (hasDerivAt_negPolyGamma_zero hz).differentiableAt.differentiableWithinAt
  | succ k ih => exact fun z hz =>
      ((hasDerivAt_primitive_one ih hz).const_add _).differentiableAt.differentiableWithinAt

theorem hasDerivAt_negPolyGamma_succ (k : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (negPolyGamma (k + 1)) (negPolyGamma k z) z :=
  (hasDerivAt_primitive_one (differentiableOn_negPolyGamma k) hz).const_add _

open Classical in
/-- `ψ⁽ⁿ⁾(z)` for an integer `n`. -/
noncomputable def complexPolyGamma (n z : ℂ) : ℂ :=
  if h : ∃ k : ℕ, n = k then iteratedDeriv h.choose Complex.digamma z
  else if h : ∃ k : ℕ, n = -(k + 1) then negPolyGamma h.choose z else 0

theorem complexPolyGamma_natCast (k : ℕ) (z : ℂ) :
    complexPolyGamma k z = iteratedDeriv k Complex.digamma z := by
  have h : ∃ j : ℕ, (k : ℂ) = j := ⟨k, rfl⟩
  have e : h.choose = k := by exact_mod_cast h.choose_spec.symm
  rw [complexPolyGamma, dite_eq_left h, e]

theorem complexPolyGamma_neg (k : ℕ) (z : ℂ) :
    complexPolyGamma (-(k + 1)) z = negPolyGamma k z := by
  have h0 : ¬∃ j : ℕ, (-((k : ℂ) + 1)) = j := fun ⟨j, hj⟩ => by
    have h1 : ((k + 1 + j : ℕ) : ℂ) = 0 := by push_cast; rw [← hj]; ring
    exact absurd (Nat.cast_eq_zero.1 h1) (by omega)
  have h : ∃ j : ℕ, (-((k : ℂ) + 1)) = -(j + 1) := ⟨k, rfl⟩
  have e : h.choose = k := by
    have := h.choose_spec
    rw [neg_inj, add_left_inj] at this
    exact_mod_cast this.symm
  rw [complexPolyGamma, dite_eq_right h0, dite_eq_left h, e]

/-- Where `ψ⁽ⁿ⁾` is holomorphic: `n ≥ 0` off the poles, `n < 0` off `(-∞, 0]`. -/
def PolyGammaDomain (n : ℂ) : Set ℂ :=
  {z | (∃ k : ℕ, n = k) ∧ (∀ m : ℕ, z ≠ -m) ∨ (∃ k : ℕ, n = -(k + 1)) ∧ z ∈ Complex.slitPlane}

/-- `(ψ⁽ⁿ⁾)' = ψ⁽ⁿ⁺¹⁾`. -/
theorem hasDerivAt_complexPolyGamma {n z : ℂ} (h : z ∈ PolyGammaDomain n) :
    HasDerivAt (complexPolyGamma n) (complexPolyGamma (n + 1) z) z := by
  rcases h with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · rw [funext (complexPolyGamma_natCast k), show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      complexPolyGamma_natCast]
    exact hasDerivAt_iteratedDeriv_digamma k hz
  · rw [funext (complexPolyGamma_neg k)]
    cases k with
    | zero =>
      rw [show -(((0 : ℕ) : ℂ) + 1) + 1 = ((0 : ℕ) : ℂ) by simp, complexPolyGamma_natCast,
        iteratedDeriv_zero]
      exact hasDerivAt_negPolyGamma_zero hz
    | succ k =>
      rw [show -(((k + 1 : ℕ) : ℂ) + 1) + 1 = -((k : ℂ) + 1) by push_cast; ring,
        complexPolyGamma_neg]
      exact hasDerivAt_negPolyGamma_succ k hz

theorem polyGammaDomain_add_one {n z : ℂ} (h : z ∈ PolyGammaDomain n) :
    z ∈ PolyGammaDomain (n + 1) := by
  rcases h with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · exact Or.inl ⟨⟨k + 1, by push_cast; rfl⟩, hz⟩
  · cases k with
    | zero => exact Or.inl ⟨⟨0, by simp⟩, slitPlane_subset_gammaRegular hz⟩
    | succ k => exact Or.inr ⟨⟨k, by push_cast; ring⟩, hz⟩

/-! ### Over ℝ -/

/-- `ψ⁽ⁿ⁾(x)` over ℝ, for an integer `n`. -/
noncomputable def realPolyGamma (n x : ℝ) : ℝ := (complexPolyGamma n x).re

/-- Where `ψ⁽ⁿ⁾` is real and smooth: `n ≥ 0` off the poles, `n < 0` for `x > 0`. -/
def RealPolyGammaDomain (n : ℝ) : Set ℝ :=
  {x | (∃ k : ℕ, n = k) ∧ (∀ m : ℕ, x ≠ -m) ∨ (∃ k : ℕ, n = -(k + 1)) ∧ 0 < x}

theorem realPolyGammaDomain_ofReal {n x : ℝ} (h : x ∈ RealPolyGammaDomain n) :
    (x : ℂ) ∈ PolyGammaDomain n := by
  rcases h with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · exact Or.inl ⟨⟨k, by push_cast; rfl⟩, fun m hm => hz m (by exact_mod_cast hm)⟩
  · exact Or.inr ⟨⟨k, by push_cast; rfl⟩, Or.inl (by simpa using hz)⟩

/-- `(ψ⁽ⁿ⁾)' = ψ⁽ⁿ⁺¹⁾` over ℝ. -/
theorem hasDerivAt_realPolyGamma {n x : ℝ} (h : x ∈ RealPolyGammaDomain n) :
    HasDerivAt (realPolyGamma n) (realPolyGamma (n + 1) x) x := by
  have h1 := (hasDerivAt_complexPolyGamma (realPolyGammaDomain_ofReal h)).real_of_complex
  refine h1.congr_deriv ?_
  rw [realPolyGamma]
  push_cast
  rfl

/-- The derivative of a function that is real on the reals near `x` is real. -/
theorem im_deriv_eq_zero {f : ℂ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (h : ∀ᶠ y : ℝ in 𝓝 x, (f y).im = 0) : f'.im = 0 := by
  have h1 : HasDerivAt (fun y : ℝ => (f y).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.comp_ofReal
  exact h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h)

theorem im_primitive_one {f : ℂ → ℂ} (hf : ∀ y : ℝ, 0 < y → (f y).im = 0) {x : ℝ} (hx : 0 < x) :
    (primitive (fun w => f (1 + w)) (x - 1 : ℂ)).im = 0 := by
  have h1 : primitive (fun w => f (1 + w)) (x - 1 : ℂ) =
      ((∫ t in (0 : ℝ)..x - 1, (f (1 + t)).re : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, primitive_ofReal,
      ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : 0 < 1 + t := by
      rcases le_total 0 (x - 1) with h | h
      · rw [uIcc_of_le h] at ht; linarith [ht.1]
      · rw [uIcc_of_ge h] at ht; linarith [ht.1]
    have := hf _ ht'
    push_cast at this ⊢
    exact Complex.ext (by simp) (by simpa using this)
  rw [h1, Complex.ofReal_im]

theorem im_digamma (k : ℕ) {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) :
    (iteratedDeriv k Complex.digamma x).im = 0 := by
  have hr : ∀ {y : ℝ}, (∀ m : ℕ, y ≠ -m) → (y : ℂ) ∈ gammaRegular := fun h m hm =>
    h m (by exact_mod_cast hm)
  have hev : ∀ {y : ℝ}, (∀ m : ℕ, y ≠ -m) → ∀ᶠ v : ℝ in 𝓝 y, ∀ m : ℕ, v ≠ -m := fun h =>
    (Complex.continuous_ofReal.continuousAt.eventually (isOpen_gammaRegular.mem_nhds (hr h))).mono
      fun v hv m hm => hv m (by rw [hm]; push_cast; rfl)
  induction k generalizing x with
  | zero =>
    have h1 : (deriv Complex.Gamma x).im = 0 :=
      im_deriv_eq_zero (Complex.differentiableAt_Gamma _ (hr hx)).hasDerivAt
        (.of_forall fun y => by rw [Complex.Gamma_ofReal, Complex.ofReal_im])
    have h2 : deriv Complex.Gamma x = ((deriv Complex.Gamma x).re : ℂ) :=
      Complex.ext rfl (by simpa using h1)
    rw [iteratedDeriv_zero, Complex.digamma_def, logDeriv_apply, h2, Complex.Gamma_ofReal,
      ← Complex.ofReal_div, Complex.ofReal_im]
  | succ k ih =>
    exact im_deriv_eq_zero (hasDerivAt_iteratedDeriv_digamma k (hr hx))
      ((hev hx).mono fun v hv => ih hv)

theorem im_negPolyGamma (k : ℕ) {x : ℝ} (hx : 0 < x) : (negPolyGamma k x).im = 0 := by
  induction k generalizing x with
  | zero =>
    refine im_primitive_one (fun y hy => ?_) hx
    simpa using im_digamma 0 (x := y) fun m hm => by
      rw [hm] at hy; linarith [m.cast_nonneg (α := ℝ)]
  | succ k ih =>
    have h1 : (∫ t : ℝ in 0..1, negPolyGamma k t) =
        ((∫ t : ℝ in 0..1, (negPolyGamma k t).re : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae (.of_forall fun t ht => ?_)
      rw [uIoc_of_le zero_le_one] at ht
      exact Complex.ext rfl (by simpa using ih ht.1)
    simp only [negPolyGamma]
    rw [Complex.add_im, h1, Complex.ofReal_im, im_primitive_one (fun y hy => ih hy) hx, add_zero]

/-- The complex function extends the real one. -/
theorem complexPolyGamma_ofReal {n x : ℝ} (h : x ∈ RealPolyGammaDomain n) :
    complexPolyGamma n x = realPolyGamma n x := by
  refine Complex.ext rfl ?_
  rw [Complex.ofReal_im]
  rcases h with ⟨⟨k, rfl⟩, hz⟩ | ⟨⟨k, rfl⟩, hz⟩
  · rw [Complex.ofReal_natCast, complexPolyGamma_natCast]
    exact im_digamma k hz
  · rw [show ((-((k : ℝ) + 1) : ℝ) : ℂ) = -((k : ℂ) + 1) by push_cast; rfl, complexPolyGamma_neg]
    exact im_negPolyGamma k hz

/-- `exp (ψ⁽⁻¹⁾ z) = Γ z`: the antiderivative of the digamma function is a logarithm of `Γ`. -/
theorem exp_negPolyGamma_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.exp (negPolyGamma 0 z) = Complex.Gamma z := by
  have hd : ∀ w ∈ Complex.slitPlane,
      HasDerivAt (fun v => Complex.exp (-negPolyGamma 0 v) * Complex.Gamma v) 0 w := fun w hw => by
    have hr := slitPlane_subset_gammaRegular hw
    have hG := Complex.Gamma_ne_zero hr
    refine ((hasDerivAt_negPolyGamma_zero hw).fun_neg.cexp.fun_mul
      (Complex.differentiableAt_Gamma w hr).hasDerivAt).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
    ring
  have hc := Complex.isOpen_slitPlane.is_const_of_deriv_eq_zero
    (Complex.starConvex_one_slitPlane.isPathConnected
      Complex.one_mem_slitPlane).isConnected.isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv)
    hz Complex.one_mem_slitPlane
  have h1 : negPolyGamma 0 1 = 0 := by simp [negPolyGamma, primitive]
  simp only [h1, neg_zero, Complex.exp_zero, Complex.Gamma_one, one_mul, Complex.exp_neg] at hc
  have he := Complex.exp_ne_zero (negPolyGamma 0 z)
  field_simp at hc
  exact hc.symm

end OSR.Toolkit
