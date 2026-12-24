module
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section
/-!
# Rules whose result is `K Π(n; arcsin w | m)` with `w²` a quotient of linear functions of `k`

`k` is `sin (e + f x)` or `csc (e + f x)`, and `K` is a product of square roots with a constant
square. Over ℂ `K` is constant near each point off the cuts, so that only the derivative of `Π`
counts, and it follows from the derivative of `w²`.
-/
namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

variable {t : ℂ}

/-- The derivative of `K Π(n; arcsin w | m)`, from `W = w²` and `W' = 2 w w'`. -/
theorem factorPi_complex {K w W : ℂ → ℂ} {C W' n m : ℂ} (hK : DifferentiableAt ℂ K t)
    (hK2 : ∀ᶠ v in 𝓝 t, K v ^ 2 = C) (hK0 : K t ≠ 0) (hw : DifferentiableAt ℂ w t)
    (hW : ∀ v, w v ^ 2 = W v) (hW' : HasDerivAt W W' t) (hw0 : w t ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 1 - W v ∈ Complex.slitPlane ∧ 1 - m * W v ∈ Complex.slitPlane ∧
      1 - n * W v ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (FnC.arcsin (w v)) m) ∧
      HasDerivAt (fun v => K v * complexEllipticPi n (FnC.arcsin (w v)) m)
        (K t * (((1 - n * W t) * FnC.sqrt (1 - m * W t))⁻¹ *
          ((FnC.sqrt (1 - W t))⁻¹ * (W' * (2 * w t)⁻¹)))) t := by
  have h1 : 2 * w t * deriv w t = W' := by
    have := (hw.hasDerivAt.fun_pow 2).congr_of_eventuallyEq (.of_forall fun v => (hW v).symm)
    simpa using this.unique hW'
  obtain ⟨p1, p2⟩ := arcsinPi_complex (n := n) (m := m) (by simpa only [hW] using h) hw.hasDerivAt
  refine ⟨p1, (const_factor hK hK2 hK0 p2).congr_deriv ?_⟩
  rw [hW, ← h1]
  field_simp

/-- The same with the square roots of `M₁ = 1 - W` and `M₂ = 1 - m W` in `K`: they cancel. -/
theorem rootsPi_complex {P M₁ M₂ w W : ℂ → ℂ} {C W' n m : ℂ} (hP : DifferentiableAt ℂ P t)
    (hP0 : P t ≠ 0) (hw : DifferentiableAt ℂ w t) (hW : ∀ v, w v ^ 2 = W v)
    (hW' : HasDerivAt W W' t) (hw0 : w t ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, M₁ v ∈ Complex.slitPlane ∧ M₂ v ∈ Complex.slitPlane ∧
      1 - n * W v ∈ Complex.slitPlane ∧ M₁ v = 1 - W v ∧ M₂ v = 1 - m * W v ∧
        P v ^ 2 * (M₁ v * M₂ v) = C) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (FnC.arcsin (w v)) m) ∧
      HasDerivAt (fun v => P v * (FnC.sqrt (M₁ v) * FnC.sqrt (M₂ v)) *
          complexEllipticPi n (FnC.arcsin (w v)) m)
        (P t * (1 - n * W t)⁻¹ * (W' * (2 * w t)⁻¹)) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.self_of_nhds
  have r1 := complexSqrt_ne_zero h1
  have r2 := complexSqrt_ne_zero h2
  have d1 : DifferentiableAt ℂ (fun v => FnC.sqrt (M₁ v)) t :=
    (complexSqrt_differentiable (u := fun v => 1 - W v) (h4 ▸ h1)
      (hW'.differentiableAt.const_sub 1)).congr_of_eventuallyEq
      (h.mono fun v hv => by dsimp only; rw [hv.2.2.2.1])
  have d2 : DifferentiableAt ℂ (fun v => FnC.sqrt (M₂ v)) t :=
    (complexSqrt_differentiable (u := fun v => 1 - m * W v) (h5 ▸ h2)
      ((hW'.differentiableAt.const_mul m).const_sub 1)).congr_of_eventuallyEq
      (h.mono fun v hv => by dsimp only; rw [hv.2.2.2.2.1])
  obtain ⟨p1, p2⟩ := factorPi_complex (n := n) (m := m) (C := C) (hP.fun_mul (d1.fun_mul d2))
    (h.mono fun v hv => by rw [mul_pow, mul_pow, sq, sq, hv.2.2.2.2.2])
    (mul_ne_zero hP0 (mul_ne_zero r1 r2)) hw hW hW' hw0
    (h.mono fun v hv => ⟨hv.2.2.2.1 ▸ hv.1, hv.2.2.2.2.1 ▸ hv.2.1, hv.2.2.1⟩)
  refine ⟨p1, p2.congr_deriv ?_⟩
  rw [← h4, ← h5]
  field_simp

/-- `W = r (c + d k)/(a + b k)`, with the terms in the order of RUBI's rules. `g² (1 - k²)` is
constant: `g` is `1/cos` for `k = sin` and `tan` for `k = csc`. -/
theorem twoRootsPi_complex {k g w : ℂ → ℂ} {a b c d r c₁ σ k' n : ℂ}
    (hr : r = (a + b) * (c + d)⁻¹) (hab : a + b ≠ 0) (hab' : a + -b ≠ 0) (hcd : c + d ≠ 0)
    (hcd' : c + -d ≠ 0) (hdet : a * d + -(b * c) ≠ 0) (hc : c₁ ≠ 0) (hk : HasDerivAt k k' t)
    (hg : DifferentiableAt ℂ g t) (hg0 : g t ≠ 0)
    (hw : DifferentiableAt ℂ w t) (hW : ∀ v, w v ^ 2 = r * (c + d * k v) * (a + b * k v)⁻¹)
    (h : ∀ᶠ v in 𝓝 t, c + d * k v ≠ 0 ∧ g v ^ 2 * (1 - k v ^ 2) = σ ∧
      (a * d + -(b * c)) * (1 + -k v) * ((a + b * k v)⁻¹ * (c + d)⁻¹) ∈ Complex.slitPlane ∧
      (b * c + -(a * d)) * (1 + k v) * ((a + b * k v)⁻¹ * (c + -d)⁻¹) ∈ Complex.slitPlane ∧
      1 - n * (r * (c + d * k v) * (a + b * k v)⁻¹) ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (FnC.arcsin (w v))
        ((a + -b) * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹))) ∧
      HasDerivAt (fun v => c₁ * (a + b * k v) * g v *
          (FnC.sqrt ((a * d + -(b * c)) * (1 + -k v) * ((a + b * k v)⁻¹ * (c + d)⁻¹)) *
            FnC.sqrt ((b * c + -(a * d)) * (1 + k v) * ((a + b * k v)⁻¹ * (c + -d)⁻¹))) *
          complexEllipticPi n (FnC.arcsin (w v)) ((a + -b) * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹)))
        (c₁ * (g t * k') * (a * d + -(b * c)) * r *
          ((1 - n * (r * (c + d * k t) * (a + b * k t)⁻¹)) * (a + b * k t) * (2 * w t))⁻¹) t := by
  have hA : ∀ᶠ v in 𝓝 t, a + b * k v ≠ 0 := h.mono fun v hv =>
    fun h0 => Complex.slitPlane_ne_zero hv.2.2.1 (by simp [h0])
  have r0 : r ≠ 0 := hr ▸ mul_ne_zero hab (inv_ne_zero hcd)
  have hA0 := hA.self_of_nhds
  have h0 := h.self_of_nhds
  have hw0 : w t ≠ 0 := fun hw => mul_ne_zero (mul_ne_zero r0 h0.1) (inv_ne_zero hA0) (by
    rw [← hW, hw]; ring)
  have hAd := (hk.const_mul b).const_add a
  have hW' : HasDerivAt (fun v => r * (c + d * k v) * (a + b * k v)⁻¹)
      (r * (a * d + -(b * c)) * k' * ((a + b * k t) ^ 2)⁻¹) t :=
    ((((hk.const_mul d).const_add c).const_mul r).fun_mul (hAd.fun_inv hA0)).congr_deriv (by
      field_simp; ring)
  obtain ⟨p1, p2⟩ := rootsPi_complex (n := n) (m := (a + -b) * (c + d) * ((c + -d)⁻¹ * (a + b)⁻¹))
    (P := fun v => c₁ * (a + b * k v) * g v)
    (M₁ := fun v => (a * d + -(b * c)) * (1 + -k v) * ((a + b * k v)⁻¹ * (c + d)⁻¹))
    (M₂ := fun v => (b * c + -(a * d)) * (1 + k v) * ((a + b * k v)⁻¹ * (c + -d)⁻¹))
    (C := -(c₁ ^ 2 * σ * (a * d + -(b * c)) ^ 2 * ((c + d)⁻¹ * (c + -d)⁻¹)))
    ((hAd.differentiableAt.const_mul c₁).fun_mul hg) (mul_ne_zero (mul_ne_zero hc hA0) hg0) hw hW hW' hw0
    (by
      filter_upwards [h, hA] with v hv hv0
      refine ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2, ?_, ?_, ?_⟩
      · rw [hr]; field_simp; ring
      · rw [hr]; field_simp; ring
      · rw [← hv.2.1]; field_simp; ring)
  refine ⟨p1, p2.congr_deriv ?_⟩
  field_simp

/-! ### Terms that vary -/

/-- A term that varies has no zero where its square root has a value all around. -/
theorem Varies.slit {f : ℂ → ℂ} (h : Varies t f) (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ f v)
    (hf : ∀ᶠ v in 𝓝 t, f v ∈ Complex.slitPlane ∨ f v = 0) : f t ∈ Complex.slitPlane := by
  refine hf.self_of_nhds.resolve_right fun h0 => ?_
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have ha : AnalyticAt ℂ f t := DifferentiableOn.analyticAt (s := Metric.ball t r)
    (fun v hv => (hb v hv).differentiableWithinAt) (Metric.ball_mem_nhds t hr)
  rcases ha.eventually_constant_or_nhds_le_map_nhds with hc | hc
  · exact h.not_const _ hc
  · refine (EllipticRoot.complex .none).zero ?_
    rw [← h0]
    exact hc (hf.mono fun v hv => ⟨intValue?_two_complex, hv⟩)

/-- `(α + β k)/(γ + δ k)` varies with `k`. -/
theorem Varies.ratio {k : ℂ → ℂ} (h : Varies t k) {α β γ δ : ℂ} (h0 : β * γ + -(α * δ) ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, γ + δ * k v ≠ 0) : Varies t fun v => (α + β * k v) * (γ + δ * k v)⁻¹ := by
  refine h.comp (g := fun w => (α + β * w) * (γ + δ * w)⁻¹)
    (g' := fun w => (β * γ + -(α * δ)) * (γ + δ * w)⁻¹ ^ 2) (hd.mono fun v hv =>
      ⟨?_, mul_ne_zero h0 (pow_ne_zero _ (inv_ne_zero hv))⟩)
  have h1 := ((hasDerivAt_id' (k v)).const_mul β).const_add α
  have h2 := (((hasDerivAt_id' (k v)).const_mul δ).const_add γ).fun_inv hv
  refine (h1.fun_mul h2).congr_deriv ?_
  field_simp
  ring

/-- `csc (e + f v)` varies. -/
theorem cosecant_varies {e f : ℂ} (hf : f ≠ 0) (h : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0) :
    Varies t fun v => FnC.csc (e + f * v) :=
  ((sine_varies hf t).comp (g := fun w => w⁻¹) (g' := fun w => -(w ^ 2)⁻¹) (h.mono fun v hv =>
    ⟨hasDerivAt_inv hv, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv))⟩)).congr fun v => by
      simp [FnC.csc]

/-! ### Cosecant and cotangent -/

open OSR OSR.Calculus Filter Topology
theorem cosecant_deriv {e f t : ℂ} (h : Complex.sin (e + f * t) ≠ 0) :
    HasDerivAt (fun v => FnC.csc (e + f * v))
      (-(f * Complex.cos (e + f * t) * (Complex.sin (e + f * t) ^ 2)⁻¹)) t := by
  have h1 : HasDerivAt (fun v => Complex.sin (e + f * v)) (f * Complex.cos (e + f * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul f).const_add e).csin
  simpa [FnC.csc, div_eq_mul_inv] using h1.fun_inv h
theorem complexCot_ne {u : ℂ} (h : Complex.cos u ≠ 0) (h' : Complex.sin u ≠ 0) : Complex.cot u ≠ 0 := by
  rw [Complex.cot_eq_cos_div_sin]; exact div_ne_zero h h'

/-- `csc² u = 1` where `cos u = 0`. -/
theorem cosecant_sq_of_cos {u : ℂ} (h : Complex.cos u = 0) : FnC.csc u ^ 2 = 1 := by
  have h1 := Complex.sin_sq_add_cos_sq u
  rw [h] at h1
  have : Complex.sin u ^ 2 = 1 := by linear_combination h1
  simp [FnC.csc, this]

/-- `tan² u (1 - csc² u) = -1`. -/
theorem tan_cosecant {u : ℂ} (h : Complex.cos u ≠ 0) (h' : Complex.sin u ≠ 0) :
    Complex.tan u ^ 2 * (1 - FnC.csc u ^ 2) = -1 := by
  have := Complex.sin_sq_add_cos_sq u
  simp only [FnC.csc, Complex.tan_eq_sin_div_cos]
  field_simp
  linear_combination this

/-- A function that agrees with a varying one near `t` varies. -/
theorem Varies.congr_near {f g : ℂ → ℂ} (h : Varies t f) (hg : ∀ᶠ v in 𝓝 t, g v = f v) :
    Varies t g := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (hk.and (nhdsWithin_le_nhds hg.eventually_nhds)).mono fun v hv => ⟨hv.1.1.congr_of_eventuallyEq hv.2, hv.1.2⟩⟩

/-- `-cot² u = 1 - csc² u`. -/
theorem cot_cosecant {u : ℂ} (h' : Complex.sin u ≠ 0) :
    -Complex.cot u ^ 2 = 1 - FnC.csc u ^ 2 := by
  have := Complex.sin_sq_add_cos_sq u
  simp only [FnC.csc, Complex.cot_eq_cos_div_sin]
  field_simp
  linear_combination -this

/-- `1 - csc² (e + f v)` varies. -/
theorem cosecant_sq_varies {e f t : ℂ} (hf : f ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0) :
    Varies t fun v => 1 - FnC.csc (e + f * v) ^ 2 :=
  (cosecant_varies hf h).comp (g := fun w => 1 - w ^ 2) (g' := fun w => -(2 * w))
    (h.mono fun v hv => ⟨by simpa using ((hasDerivAt_id' (FnC.csc (e + f * v))).fun_pow 2).const_sub 1,
      by simp [FnC.csc, hv]⟩)

/-- `√(-cot² u) = √(1 - csc u) √(1 + csc u)` off the cut: the two factors have the sum 2. -/
theorem cot_roots {u : ℂ} (h' : Complex.sin u ≠ 0)
    (h : -Complex.cot u ^ 2 ∈ Complex.slitPlane) :
    1 + -FnC.csc u ∈ Complex.slitPlane ∧ 1 + FnC.csc u ∈ Complex.slitPlane ∧
      FnC.sqrt (-Complex.cot u ^ 2) = FnC.sqrt (1 + -FnC.csc u) * FnC.sqrt (1 + FnC.csc u) := by
  have e : -Complex.cot u ^ 2 = (1 - 1 * FnC.csc u) * (1 + 1 * FnC.csc u) := by
    rw [cot_cosecant h']; ring
  have one : (Interp.complex.withExt .none).lt 0 1 := ⟨rfl, by simp, by simp⟩
  rw [e] at h ⊢
  have := (SlitCalc.complex .none).mul 1 1 (FnC.csc u) one one (rootOK_complex.2 h)
  simp only [rootOK_complex] at this
  simpa [Interp.withExt, Interp.complex, sub_eq_add_neg] using this

/-- The rules with the amplitude `arcsin (√(1 - csc u) / √2)`, `u = e + f v`: a factor with a constant
square times Π. -/
theorem cosecantPi_complex {K : ℂ → ℂ} {C p q r s e f : ℂ} (hK : DifferentiableAt ℂ K t)
    (hK2 : ∀ᶠ v in 𝓝 t, K v ^ 2 = C) (hK0 : K t ≠ 0) (hpq : p + q ≠ 0) (hrs : r + s ≠ 0)
    (S : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0 ∧ -Complex.cot (e + f * v) ^ 2 ∈ Complex.slitPlane ∧
      (p + q * FnC.csc (e + f * v)) * (p + q)⁻¹ ∈ Complex.slitPlane ∧
      (r + s * FnC.csc (e + f * v)) * (r + s)⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, 1 + -FnC.csc (e + f * v) ∈ Complex.slitPlane) ∧
    (∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt (1 + -FnC.csc (e + f * v)) * (FnC.sqrt 2)⁻¹) ^ 2 ∈ Complex.slitPlane) ∧
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain (2 * s * (r + s)⁻¹)
      (FnC.arcsin (FnC.sqrt (1 + -FnC.csc (e + f * v)) * (FnC.sqrt 2)⁻¹)) (2 * q * (p + q)⁻¹)) ∧
    HasDerivAt (fun v => K v * complexEllipticPi (2 * s * (r + s)⁻¹)
        (FnC.arcsin (FnC.sqrt (1 + -FnC.csc (e + f * v)) * (FnC.sqrt 2)⁻¹)) (2 * q * (p + q)⁻¹))
      (K t * (((r + s * FnC.csc (e + f * t)) * (r + s)⁻¹ *
        FnC.sqrt ((p + q * FnC.csc (e + f * t)) * (p + q)⁻¹))⁻¹ *
          (f * (Complex.cot (e + f * t) * FnC.csc (e + f * t)) *
            (2 * FnC.sqrt (-Complex.cot (e + f * t) ^ 2))⁻¹))) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have s2 : FnC.sqrt (2 : ℂ) ≠ 0 := fun h => by simpa [h] using sq 2
  have two : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have T : ∀ᶠ v in 𝓝 t, 1 + -FnC.csc (e + f * v) ∈ Complex.slitPlane ∧
      (1 + FnC.csc (e + f * v)) * 2⁻¹ ∈ Complex.slitPlane ∧
      FnC.sqrt (1 + FnC.csc (e + f * v)) =
        FnC.sqrt 2 * FnC.sqrt ((1 + FnC.csc (e + f * v)) * 2⁻¹) := S.mono fun v hv => by
    have h := cot_roots hv.1 hv.2.1
    have := slit_scale (r := 2) (u := (1 + FnC.csc (e + f * v)) * 2⁻¹) two_pos (by push_cast; ring) h.2.1
    exact ⟨h.1, this.1, by simpa using this.2⟩
  have S0 := S.self_of_nhds
  have T0 := T.self_of_nhds
  have hk := cosecant_deriv S0.1
  have hW : ∀ v, (FnC.sqrt (1 + -FnC.csc (e + f * v)) * (FnC.sqrt 2)⁻¹) ^ 2 =
      (1 + -FnC.csc (e + f * v)) * 2⁻¹ := fun v => by rw [mul_pow, inv_pow, sq, sq]
  have hW' := (hk.fun_neg.const_add 1).mul_const (2 : ℂ)⁻¹
  have q1 := complexSqrt_ne_zero T0.1
  obtain ⟨p1, p2⟩ := factorPi_complex (n := 2 * s * (r + s)⁻¹) (m := 2 * q * (p + q)⁻¹) hK hK2 hK0
    ((complexSqrt_differentiable (u := fun v => 1 + -FnC.csc (e + f * v)) T0.1
      (hk.fun_neg.const_add 1).differentiableAt).mul_const _) hW hW' (mul_ne_zero q1 (inv_ne_zero s2)) (by
      filter_upwards [S, T] with v l1 l2
      refine ⟨?_, ?_, ?_⟩
      · convert l2.2.1 using 1; ring
      · convert l1.2.2.1 using 1; field_simp; ring
      · convert l1.2.2.2 using 1; field_simp; ring)
  refine ⟨T.mono fun v hv => hv.1, T.mono fun v hv => ?_, p1, p2.congr_deriv ?_⟩
  · rw [hW]; convert hv.2.1 using 1; ring
  · have e1 : 1 - 2 * s * (r + s)⁻¹ * ((1 + -FnC.csc (e + f * t)) * 2⁻¹) =
        (r + s * FnC.csc (e + f * t)) * (r + s)⁻¹ := by field_simp; ring
    have e2 : 1 - 2 * q * (p + q)⁻¹ * ((1 + -FnC.csc (e + f * t)) * 2⁻¹) =
        (p + q * FnC.csc (e + f * t)) * (p + q)⁻¹ := by field_simp; ring
    have e3 : 1 - (1 + -FnC.csc (e + f * t)) * 2⁻¹ = (1 + FnC.csc (e + f * t)) * 2⁻¹ := by ring
    rw [e1, e2, e3, (cot_roots S0.1 S0.2.1).2.2, T0.2.2]
    have q2 := complexSqrt_ne_zero T0.2.1
    have hc : Complex.cot (e + f * t) * FnC.csc (e + f * t) =
        Complex.cos (e + f * t) * (Complex.sin (e + f * t) ^ 2)⁻¹ := by
      simp only [Complex.cot_eq_cos_div_sin, FnC.csc]; field_simp
    rw [hc]
    generalize FnC.sqrt (1 + -FnC.csc (e + f * t)) = A at *
    generalize FnC.sqrt ((1 + FnC.csc (e + f * t)) * 2⁻¹) = B at *
    generalize FnC.sqrt ((p + q * FnC.csc (e + f * t)) * (p + q)⁻¹) = D at *
    generalize (r + s * FnC.csc (e + f * t)) * (r + s)⁻¹ = G at *
    have hs := S0.1
    field_simp
    rw [sq 2]

/-- A number with a positive square is real. -/
theorem real_of_sq_pos {z : ℂ} (h1 : (z ^ 2).im = 0) (h2 : 0 < (z ^ 2).re) :
    ∃ x : ℝ, z = x := by
  simp only [sq, Complex.mul_im, Complex.mul_re] at h1 h2
  have : z.im = 0 := by
    rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
    · rw [h] at h2; nlinarith [mul_self_nonneg z.im]
    · exact h
  exact ⟨z.re, Complex.ext rfl (by simpa using this)⟩

end OSR.Toolkit
