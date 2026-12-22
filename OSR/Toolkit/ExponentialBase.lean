module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.WithExt
public import OSR.Rubi.C8.S8_6.Lemmas2
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.PowerBase
public import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Exponentials `F^(q x)` whose exponent is not constant, and `Γ(s, w x)`

Where `F^(q x)` is defined near a point and `q` is not constant there, `F` is where the logarithm is
defined and the powers of `F` are `e^(p ln F)` (`ExpBase`).  `PosPow` has the sign laws of the real
powers.  `gammaPow_deriv` is the derivative of `N(x) w(x)^(-s) Γ(s, w(x))` for `N` proportional to
`w^s`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The base of a power with a nonconstant exponent. -/
structure ExpBase (I : Interp 𝕜) (P : PowerExt I) : Prop where
  rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t → (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
    (∀ᶠ v in 𝓝 t, q v = q t) ∨
      I.lnDefined F ∧ ∀ p, P.powDefined F p ∧ P.pow F p = I.exp (I.ln F * p)
  ln_ne : ∀ F, I.lnDefined F → F ≠ 1 → I.ln F ≠ 0

/-- A continuous function with integer values near a point is constant near it. -/
theorem eventually_const_of_int {𝕜 : Type} [RCLike 𝕜] {q : 𝕜 → 𝕜} {t : 𝕜} (hq : ContinuousAt q t)
    (h : ∀ᶠ v in 𝓝 t, ∃ k : ℤ, q v = k) : ∀ᶠ v in 𝓝 t, q v = q t := by
  obtain ⟨k, hk⟩ := h.self_of_nhds
  filter_upwards [h, hq.eventually (Metric.ball_mem_nhds _ one_pos)] with w ⟨j, hj⟩ hw
  rw [hj, hk, dist_eq_norm, ← Int.cast_sub, ← RCLike.ofReal_intCast,
    RCLike.norm_ofReal] at hw
  have : |j - k| < 1 := by exact_mod_cast hw
  rw [Int.abs_lt_one_iff, sub_eq_zero] at this
  rw [hj, hk, this]

theorem ExpBase.real (E : Ext ℝ) : ExpBase (Interp.real.withExt E) (PowerExt.realWith E) where
  rigid F q t hq h := by
    by_cases hF : 0 < F
    · exact .inr ⟨hF, fun p => ⟨.inl hF, Real.rpow_def_of_pos hF p⟩⟩
    · exact .inl (eventually_const_of_int hq (h.mono fun v hv => (hv.resolve_left hF).2))
  ln_ne _ hF h1 := Real.log_ne_zero_of_pos_of_ne_one hF h1

theorem ExpBase.complex (E : Ext ℂ) :
    ExpBase (Interp.complex.withExt E) (PowerExt.complexWith E) where
  rigid F q t hq h := by
    by_cases hF : F ∈ Complex.slitPlane
    · have h0 := Complex.slitPlane_ne_zero hF
      exact .inr ⟨h0, fun p => ⟨.inl hF, Complex.cpow_def_of_ne_zero h0 p⟩⟩
    · exact .inl (eventually_const_of_int hq (h.mono fun v hv => (hv.resolve_left hF).2))
  ln_ne F hF h1 h0 := h1 (by
    have h2 : Complex.log F = 0 := h0
    rw [← Complex.exp_log hF, h2, Complex.exp_zero])

/-- A function with a derivative that is not `0` is not constant near the point. -/
theorem ExpBase.of_deriv (B : ExpBase I P) {F q' t : 𝕜} {q : 𝕜 → 𝕜} (hq : HasDerivAt q q' t)
    (h0 : q' ≠ 0) (h : ∀ᶠ v in 𝓝 t, P.powDefined F (q v)) :
    I.lnDefined F ∧ ∀ p, P.powDefined F p ∧ P.pow F p = I.exp (I.ln F * p) :=
  (B.rigid F q t hq.continuousAt h).resolve_left fun hc =>
    h0 (hq.unique ((hasDerivAt_const t (q t)).congr_of_eventuallyEq hc))

/-- The same for a second derivative that is not `0`. -/
theorem ExpBase.of_deriv_two (B : ExpBase I P) {F r' t : 𝕜} {q r : 𝕜 → 𝕜}
    (hq : ∀ᶠ v in 𝓝 t, HasDerivAt q (r v) v) (hr : HasDerivAt r r' t) (h0 : r' ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined F (q v)) :
    I.lnDefined F ∧ ∀ p, P.powDefined F p ∧ P.pow F p = I.exp (I.ln F * p) :=
  (B.rigid F q t hq.self_of_nhds.continuousAt h).resolve_left fun hc =>
    h0 (hr.unique ((hasDerivAt_const t (0 : 𝕜)).congr_of_eventuallyEq (by
      filter_upwards [hq, hc.eventually_nhds] with v h1 h2
      exact h1.unique ((hasDerivAt_const v (q t)).congr_of_eventuallyEq h2))))

/-- The sign laws of the real powers. -/
structure PosPow (I : Interp 𝕜) (P : PowerExt I) : Prop where
  /-- `u^n > 0` where it is defined, unless `n` is an odd integer. -/
  even : ∀ u n : 𝕜, ((∀ k : ℤ, ¬n = k) ∨ ∃ k : ℤ, n * (2 : 𝕜)⁻¹ = k) → P.powDefined u n →
    I.lt 0 (P.pow u n)
  any : ∀ u p, I.lt 0 u → P.powDefined u p
  mul : ∀ a b, I.lt 0 a → I.lt 0 b → I.lt 0 (a * b)
  neg : ∀ a, I.lt a 0 → I.lt 0 (-a)
  ne : ∀ a, I.lt 0 a → a ≠ 0

theorem PosPow.real (E : Ext ℝ) : PosPow (Interp.real.withExt E) (PowerExt.realWith E) where
  even u n hn h := by
    rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.rpow_pos_of_pos h n
    · obtain ⟨j, hj⟩ := hn.resolve_left fun h => h k rfl
      have e : (k : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
      change 0 < u ^ (k : ℝ)
      rw [e, Real.rpow_intCast]
      exact (even_two_mul j).zpow_pos h0
  any _ _ h := .inl h
  mul _ _ := mul_pos
  neg _ := neg_pos.2
  ne _ h := ne_of_gt h

theorem realGammaDomain_of_pos (k : ℤ) (hk : (0 : ℝ) < k) (z : ℝ) : z ∈ RealGammaDomain k := by
  have h : 0 < k := by exact_mod_cast hk
  refine .inr ⟨(k - 1).toNat, ?_⟩
  have h2 : (((k - 1).toNat : ℤ) : ℝ) = ((k - 1 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
  push_cast at h2
  rw [h2]
  ring

theorem gammaDomain_of_pos (k : ℤ) (hk : (0 : ℂ).re < (k : ℂ).re) (z : ℂ) : z ∈ GammaDomain k := by
  have h : 0 < k := by simpa using hk
  refine .inr ⟨(k - 1).toNat, ?_⟩
  have h2 : (((k - 1).toNat : ℤ) : ℂ) = ((k - 1 : ℤ) : ℂ) := by rw [Int.toNat_of_nonneg (by omega)]
  push_cast at h2
  rw [h2]
  ring

/-- The derivative of `N w^(-s) Γ(s, w)` where `N' / N = s w' / w`. -/
theorem gammaPow_deriv {Γ : 𝕜 → 𝕜 → 𝕜} {D : 𝕜 → Set 𝕜} (gp : Rubi.S8_6.IncompleteGammaPow I P Γ D)
    (K : PowerCalc I P) (A : PowerAlg I P) {N w : 𝕜 → 𝕜} {N' w' s t : 𝕜}
    (hN : HasDerivAt N N' t) (hw : HasDerivAt w w' t) (hD : w t ∈ D s) (hs : P.powDefined (w t) s)
    (h : N' * w t = s * w' * N t) :
    HasDerivAt (fun v => N v * (P.pow (w v) s)⁻¹ * Γ s (w v))
      (-(N t * I.exp (-w t) * w' * (w t)⁻¹)) t := by
  have h0 := K.ne_zero _ _ hs
  have h1 := A.ne_zero _ _ hs
  have e : P.pow (w t) (s + -1) = P.pow (w t) s * (w t)⁻¹ := by
    simpa using K.pow_add_int (w t) s (-1) h0
  have H := (hN.fun_mul ((K.hasDerivAt_comp' hs hw).fun_inv h1)).fun_mul
    ((gp.deriv s _ hD h0).2.comp t hw)
  refine H.congr_deriv ?_
  simp only [Function.comp, e]
  rw [show N' = s * w' * N t * (w t)⁻¹ by rw [← h, mul_inv_cancel_right₀ h0]]
  field_simp
  ring

/-- `√(π/2) √(2/π) = 1`. -/
theorem rootPiHalf_real (E : Ext ℝ) : let I := Interp.real.withExt E
    I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1 := by
  have h1 : 0 < Real.pi * 2⁻¹ := by positivity
  have h2 : 0 < 2 * Real.pi⁻¹ := by positivity
  refine ⟨((RootCalc.real E).pos _ h1).1, ((RootCalc.real E).pos _ h2).1, ?_⟩
  change √(Real.pi * 2⁻¹) * √(2 * Real.pi⁻¹) = 1
  rw [← Real.sqrt_mul h1.le, show Real.pi * 2⁻¹ * (2 * Real.pi⁻¹) = 1 by field_simp, Real.sqrt_one]

theorem rootPiHalf_complex (E : Ext ℂ) : let I := Interp.complex.withExt E
    I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1 := by
  have h1 : 0 < Real.pi * 2⁻¹ := by positivity
  have h2 : 0 < 2 * Real.pi⁻¹ := by positivity
  have e1 : (Real.pi : ℂ) * 2⁻¹ = ((Real.pi * 2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e2 : 2 * (Real.pi : ℂ)⁻¹ = ((2 * Real.pi⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hp : ∀ r : ℝ, 0 < r → (Interp.complex.withExt E).lt 0 (r : ℂ) := fun r hr =>
    ⟨by simp, by simp, by simpa using hr⟩
  refine ⟨((RootCalc.complex E).pos _ (e1 ▸ hp _ h1)).1,
    ((RootCalc.complex E).pos _ (e2 ▸ hp _ h2)).1,
    ?_⟩
  change FnC.sqrt ((Real.pi : ℂ) * 2⁻¹) * FnC.sqrt (2 * (Real.pi : ℂ)⁻¹) = 1
  rw [e1, e2, FnC.sqrt, FnC.sqrt, ← Complex.mul_cpow_ofReal_nonneg h1.le h2.le,
    ← Complex.ofReal_mul, show Real.pi * 2⁻¹ * (2 * Real.pi⁻¹) = 1 by field_simp, Complex.ofReal_one, Complex.one_cpow]

end OSR.Toolkit
