module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.IntegralFunctionsAffine
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog

/-! # Polylogarithms of a function of `x` -/

@[expose] public section

noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {t : 𝕜}

/-- Two functions with the same square have the same logarithmic derivative. -/
theorem hasDerivAt_of_sq_eq (h2 : (2 : 𝕜) ≠ 0) {w r : 𝕜 → 𝕜} {ρ : 𝕜} (hw : DifferentiableAt 𝕜 w t)
    (h : ∀ᶠ v in 𝓝 t, w v ^ 2 = r v ^ 2) (hr : HasDerivAt r (r t * ρ) t) (h0 : w t ≠ 0) :
    HasDerivAt w (w t * ρ) t := by
  have e := (hw.hasDerivAt.fun_pow 2).unique ((hr.fun_pow 2).congr_of_eventuallyEq h)
  have e1 := h.self_of_nhds
  refine hw.hasDerivAt.congr_deriv (mul_left_cancel₀ (mul_ne_zero h2 h0) ?_)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at e
  linear_combination e - 2 * ρ * e1

/-- The logarithmic derivative of `1 - 2 e / (e + c x) = (c x - e) / (c x + e)`. -/
theorem hasDerivAt_moebius {e c : 𝕜} (h1 : e + c * t ≠ 0) (hD : c ^ 2 * t ^ 2 - e ^ 2 ≠ 0) :
    HasDerivAt (fun v => 1 + -(2 * e * (e + c * v)⁻¹))
      ((1 + -(2 * e * (e + c * t)⁻¹)) * (2 * e * c * (c ^ 2 * t ^ 2 - e ^ 2)⁻¹)) t := by
  refine ((((hasDerivAt_add_mul e c t).fun_inv h1).const_mul (2 * e)).fun_neg.const_add
    1).congr_deriv ?_
  field_simp
  ring

theorem moebius_ne_zero {e c : 𝕜} (h1 : e + c * t ≠ 0) (hD : c ^ 2 * t ^ 2 - e ^ 2 ≠ 0) :
    1 + -(2 * e * (e + c * t)⁻¹) ≠ 0 := by
  intro h
  refine hD ?_
  field_simp at h
  linear_combination (e + c * t) * h

/-- The derivative of `Li_(s+1) (w x)` at a point where `w` is not `0`. -/
theorem PolyLogCalc.comp (pl : PolyLogCalc I L D) {w : 𝕜 → 𝕜} {ρ s : 𝕜} (hD : w t ∈ D)
    (h0 : w t ≠ 0) (hw : HasDerivAt w (w t * ρ) t) :
    HasDerivAt (fun v => L (s + 1) (w v)) (L s (w t) * ρ) t := by
  have h := pl.hasDerivAt_mul (s := s) (c := 1) (by simpa using hD) h0 hw
  simp only [one_mul] at h
  exact h.congr_deriv (by field_simp)

/-- The derivative of `(a + b f)^p Li_(s+1) (w x)`, where `w² = ((c x - e) / (c x + e))²` and
`f' = σ c / (c² x² - e²)`. -/
theorem PolyLogCalc.arc_power (pl : PolyLogCalc I L D) (K : PowerCalc I P) (h2 : (2 : 𝕜) ≠ 0)
    {w f : 𝕜 → 𝕜} {a b c e p s σ : 𝕜} (hp : P.powDefined (a + b * f t) p)
    (hf : HasDerivAt f (σ * c * (c ^ 2 * t ^ 2 - e ^ 2)⁻¹) t) (hD : c ^ 2 * t ^ 2 - e ^ 2 ≠ 0)
    (h1 : e + c * t ≠ 0) (hw : DifferentiableAt 𝕜 w t)
    (h : ∀ᶠ v in 𝓝 t, w v ^ 2 = (1 + -(2 * e * (e + c * v)⁻¹)) ^ 2) (hL : w t ∈ D) :
    HasDerivAt (fun v => P.pow (a + b * f v) p * L (s + 1) (w v))
      ((c ^ 2 * t ^ 2 - e ^ 2)⁻¹ * (p * b * σ * c * P.pow (a + b * f t) (p + -1) * L (s + 1) (w t)
        + 2 * e * c * P.pow (a + b * f t) p * L s (w t))) t := by
  have h0 : w t ≠ 0 := fun h' => moebius_ne_zero h1 hD
    (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← h.self_of_nhds, h']; simp))
  have H1 := K.hasDerivAt_comp (f := fun v => a + b * f v) hp ((hf.const_mul b).const_add a)
  have H2 := pl.comp (s := s) hL h0 (hasDerivAt_of_sq_eq h2 hw h (hasDerivAt_moebius h1 hD) h0)
  refine (H1.fun_mul H2).congr_deriv ?_
  rw [sub_eq_add_neg]
  ring

/-- The derivative of `arctanh (c x)`, with the denominator of `PolyLogCalc.arc_power`. -/
theorem arctanh_mul (ic : InvCalc I) {c : 𝕜} (h : I.fnDefined .arctanh (c * t)) :
    c ^ 2 * t ^ 2 - 1 ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arctanh (c * v)) (-1 * c * (c ^ 2 * t ^ 2 - 1 ^ 2)⁻¹) t := by
  have h0 := ic.arctanh_ne _ h
  have hD : c ^ 2 * t ^ 2 - 1 ^ 2 ≠ 0 := fun e => h0 (by linear_combination -e)
  refine ⟨hD, ((ic.arctanh _ h).comp t linear_deriv).congr_deriv ?_⟩
  rw [show 1 - (c * t) ^ 2 = -(c ^ 2 * t ^ 2 - 1 ^ 2) by ring, inv_neg]
  ring

/-- The derivative of `arctanh (1 / (c x))`, which is that of `arctanh (c x)`. -/
theorem arctanh_inv_mul (ic : InvCalc I) {c : 𝕜} (hc : c ≠ 0) (ht : t ≠ 0)
    (h : I.fnDefined .arctanh (c * t)⁻¹) :
    c ^ 2 * t ^ 2 - 1 ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => I.fn .arctanh (c * v)⁻¹) (-1 * c * (c ^ 2 * t ^ 2 - 1 ^ 2)⁻¹) t := by
  have h0 := ic.arctanh_ne _ h
  have hD : c ^ 2 * t ^ 2 - 1 ^ 2 ≠ 0 := by
    intro e
    refine h0 ?_
    field_simp
    linear_combination e
  refine ⟨hD, ((ic.arctanh _ h).comp t (linear_deriv.fun_inv (mul_ne_zero hc ht))).congr_deriv ?_⟩
  field_simp

/-- The derivative of `(a + b f)^p Li_(s+1) (w x) / (2 c d)`, where `f` is `arctanh (c x)` or
`arctanh (1 / (c x))`, `w² = (1 - 2 / (1 + γ c x))²` with `γ = ±1`, and `e = -c² d`. -/
theorem PolyLogCalc.arctanh_power (pl : PolyLogCalc I L D) (K : PowerCalc I P) (h2 : (2 : 𝕜) ≠ 0)
    {w f : 𝕜 → 𝕜} {a b c d e p s γ : 𝕜} (hp : P.powDefined (a + b * f t) p) (hγ : γ ^ 2 = 1)
    (hc : c ≠ 0) (hd : d ≠ 0) (he : c ^ 2 * d + e = 0)
    (hf : c ^ 2 * t ^ 2 - 1 ^ 2 ≠ 0 ∧ HasDerivAt f (-1 * c * (c ^ 2 * t ^ 2 - 1 ^ 2)⁻¹) t)
    (hw : DifferentiableAt 𝕜 w t)
    (hs : ∀ᶠ v in 𝓝 t, 1 + γ * c * v ≠ 0 → w v ^ 2 = (1 + -(2 * (1 + γ * c * v)⁻¹)) ^ 2)
    (hL : w t ∈ D) :
    HasDerivAt (fun v => P.pow (a + b * f v) p * L (s + 1) (w v) * (d⁻¹ * (c⁻¹ * 2⁻¹)))
      (b * p * 2⁻¹ * (P.pow (a + b * f t) (p + -1) * L (s + 1) (w t) * (d + e * t ^ 2)⁻¹) -
        γ * (P.pow (a + b * f t) p * L s (w t) * (d + e * t ^ 2)⁻¹)) t := by
  obtain ⟨hD, hf⟩ := hf
  have hD' : (γ * c) ^ 2 * t ^ 2 - 1 ^ 2 = c ^ 2 * t ^ 2 - 1 ^ 2 := by
    linear_combination c ^ 2 * t ^ 2 * hγ
  have h1 : 1 + γ * c * t ≠ 0 := fun h =>
    hD (by linear_combination (γ * c * t - 1) * h - c ^ 2 * t ^ 2 * hγ)
  have hn : ∀ᶠ v in 𝓝 t, 1 + γ * c * v ≠ 0 :=
    (hasDerivAt_add_mul 1 (γ * c) t).continuousAt.eventually_ne h1
  have H := pl.arc_power (s := s) (σ := -γ) (c := γ * c) (e := 1) K h2 hp
    (hf.congr_deriv (by rw [hD']; linear_combination c * (c ^ 2 * t ^ 2 - 1 ^ 2)⁻¹ * hγ))
    (hD' ▸ hD) h1 hw
    (by filter_upwards [hs, hn] with v h3 h4; rw [h3 h4, mul_one]) hL
  refine (H.mul_const _).congr_deriv ?_
  rw [hD', show d + e * t ^ 2 = -(d * (c ^ 2 * t ^ 2 - 1 ^ 2)) by linear_combination t ^ 2 * he,
    inv_neg, mul_inv]
  generalize (c ^ 2 * t ^ 2 - 1 ^ 2)⁻¹ = W
  field_simp
  linear_combination -(p * b * P.pow (a + b * f t) (p + -1) * L (s + 1) (w t) * W) * hγ

theorem invCalc_realWith (E : Ext ℝ) : InvCalc (Interp.real.withExt E) :=
  ⟨InvCalc.real.root_sq, InvCalc.real.root, InvCalc.real.root_nhds, InvCalc.real.arctanh_ne,
    InvCalc.real.arctanh, InvCalc.real.arctanh_nhds, InvCalc.real.arcsinh_root,
    InvCalc.real.arcsinh, InvCalc.real.arcsinh_nhds, InvCalc.real.arccos_iff,
    InvCalc.real.arcsin_root, InvCalc.real.arcsin, InvCalc.real.arccos, InvCalc.real.arcsin_nhds,
    InvCalc.real.arcsin_ne⟩

theorem invCalc_complexWith (E : Ext ℂ) : InvCalc (Interp.complex.withExt E) :=
  ⟨InvCalc.complex.root_sq, InvCalc.complex.root, InvCalc.complex.root_nhds,
    InvCalc.complex.arctanh_ne, InvCalc.complex.arctanh, InvCalc.complex.arctanh_nhds,
    InvCalc.complex.arcsinh_root, InvCalc.complex.arcsinh, InvCalc.complex.arcsinh_nhds,
    InvCalc.complex.arccos_iff, InvCalc.complex.arcsin_root, InvCalc.complex.arcsin,
    InvCalc.complex.arccos, InvCalc.complex.arcsin_nhds, InvCalc.complex.arcsin_ne⟩

/-! ### Predicates and the derivative of a function of `x` -/

/-- `I` reads `osr1#agree[f, g]` as: `f = g` wherever both are defined. -/
def ReadsAgree (I : Interp 𝕜) : Prop :=
  ∀ f g, I.ext.pred ⟨"osr1", "agree"⟩ [f, g] [] ↔ ∀ v, f.dom v → g.dom v → f.val v = g.val v

/-- `I` reads `osr1#differentiable[u]`: `u` is differentiable where it is defined nearby. -/
def ReadsDifferentiable (I : Interp 𝕜) : Prop :=
  ∀ u, I.ext.pred ⟨"osr1", "differentiable"⟩ [u] [] ↔
    ∀ v, (∀ᶠ w in 𝓝 v, u.dom w) → DifferentiableAt 𝕜 u.val v

/-- `I` reads `calculus1#diff[u, t]` as the derivative of `u` at `t`. -/
structure ReadsDerivative (I : Interp 𝕜) : Prop where
  val : ∀ f t, I.ext.bind ⟨"calculus1", "diff"⟩ [f] [t] = deriv f t
  dom : ∀ f t, I.ext.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt 𝕜 f.val t

theorem readsAgree_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.agree ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsAgree (Interp.real.withExt E) :=
  fun f g => hE _ hl _ rfl [f, g] []

theorem readsAgree_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.agree ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsAgree (Interp.complex.withExt E) :=
  fun f g => hE _ hl _ rfl [f, g] []

theorem readsDifferentiable_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.differentiable ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsDifferentiable (Interp.real.withExt E) :=
  fun u => hE _ hl _ rfl [u] []

theorem readsDifferentiable_complex {E : Ext ℂ} {l : List HeadSem}
    (hl : Heads.differentiable ∈ l) (hE : E.Admits HeadSem.complex l) :
    ReadsDifferentiable (Interp.complex.withExt E) :=
  fun u => hE _ hl _ rfl [u] []

theorem readsDerivative_real {E : Ext ℝ} {l : List HeadSem} (hl : Heads.derivative ∈ l)
    (hE : E.Admits HeadSem.real l) : ReadsDerivative (Interp.real.withExt E) :=
  ⟨fun f t => (hE _ hl _ rfl).1 [f] [t], fun f t => (hE _ hl _ rfl).2 [f] [t]⟩

theorem readsDerivative_complex {E : Ext ℂ} {l : List HeadSem} (hl : Heads.derivative ∈ l)
    (hE : E.Admits HeadSem.complex l) : ReadsDerivative (Interp.complex.withExt E) :=
  ⟨fun f t => (hE _ hl _ rfl).1 [f] [t], fun f t => (hE _ hl _ rfl).2 [f] [t]⟩

end OSR.Toolkit
