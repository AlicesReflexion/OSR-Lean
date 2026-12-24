module

public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # Rules with `EllipticPi` and the root of a quartic, over ℂ

The integral of `(A + B x²)/((d + e x²) √S)` with `S = a + b x² + c x⁴` and `c A² = a B²` is a term with
arctan or arctanh plus a factor with a constant square times `Π(n; 2 arctan(√(B/A) x) | m)`. -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology
variable {t : ℂ}

/-- `sin² (2 arctan y)`. -/
theorem sin_two_arctan {y : ℂ} (h : 1 + y ^ 2 ∈ Complex.slitPlane) :
    Complex.sin (2 * Complex.arctan y) ^ 2 = 4 * y ^ 2 * ((1 + y ^ 2) ^ 2)⁻¹ := by
  have h0 := Complex.slitPlane_ne_zero h
  have h1 := (cos_arctan_complex h).1
  have h2 := Complex.sin_sq_add_cos_sq (Complex.arctan y)
  rw [Complex.sin_two_mul, mul_pow, mul_pow, show Complex.cos (Complex.arctan y) ^ 2 =
    1 - Complex.sin (Complex.arctan y) ^ 2 by linear_combination h2, h1]
  field_simp
  ring

/-- The elliptic part of 1.2.2.7 #13 to #16, #31, and #32: `Q = 1 + q² v²`, `S = a + b v² + c v⁴` with
`c = a q⁴`, and the factor has a constant square. -/
theorem quarticPi_complex {A B a b c d e q p : ℂ} {S T : ℂ → ℂ}
    (hS : ∀ v, S v = a + b * v ^ 2 + c * v ^ 4) (hc : c = a * q ^ 4) (hB : B = A * q ^ 2)
    (a0 : a ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) (q0 : q ≠ 0) (p0 : p ≠ 0) (hk : B * d + A * e ≠ 0)
    (hn : e + d * q ^ 2 ≠ 0) (hm : b + 2 * a * q ^ 2 ≠ 0) (hnm : c * d ^ 2 + -(b * d * e) + a * e ^ 2 ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 1 + q ^ 2 * v ^ 2 ∈ Complex.slitPlane ∧ S v ∈ Complex.slitPlane ∧
      S v * (a * (1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ ∈ Complex.slitPlane ∧
      (d + e * v ^ 2) * (a * e + c * d * v ^ 2) * (d * e * (a * (1 + q ^ 2 * v ^ 2) ^ 2))⁻¹ ∈
        Complex.slitPlane)
    (hT : HasDerivAt T (p * (a - c * t ^ 4) * (d * e) *
      (FnC.sqrt (S t) * ((d + e * t ^ 2) * (a * e + c * d * t ^ 2)))⁻¹) t) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 * (4 * d * e * q ^ 2)⁻¹))
      (2 * Complex.arctan (q * v)) (2⁻¹ + -(b * (4 * a * q ^ 2)⁻¹))) ∧
    HasDerivAt (fun v => -((B * d + -(A * e)) * T v * (2 * d * e * p)⁻¹) +
      (B * d + A * e) * (4 * d * e * q)⁻¹ * ((1 + q ^ 2 * v ^ 2) *
        FnC.sqrt (S v * (a * (1 + q ^ 2 * v ^ 2) ^ 2)⁻¹) * (FnC.sqrt (S v))⁻¹) *
          complexEllipticPi (-((e + -(d * q ^ 2)) ^ 2 * (4 * d * e * q ^ 2)⁻¹))
            (2 * Complex.arctan (q * v)) (2⁻¹ + -(b * (4 * a * q ^ 2)⁻¹)))
      ((A + B * t ^ 2) * ((d + e * t ^ 2) * FnC.sqrt (S t))⁻¹) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  obtain rfl : S = fun v => a + b * v ^ 2 + c * v ^ 4 := funext hS
  have w : ∀ v, 1 + (q * v) ^ 2 = 1 + q ^ 2 * v ^ 2 := fun v => by ring
  have hM : ∀ v, 1 + q ^ 2 * v ^ 2 ∈ Complex.slitPlane →
      1 - (2⁻¹ + -(b * (4 * a * q ^ 2)⁻¹)) * Complex.sin (2 * Complex.arctan (q * v)) ^ 2 =
        (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ := fun v hv => by
    have hQ := Complex.slitPlane_ne_zero hv
    rw [sin_two_arctan (by rwa [w]), w, hc]
    field_simp
    ring
  have hN : ∀ v, 1 + q ^ 2 * v ^ 2 ∈ Complex.slitPlane →
      1 - -((e + -(d * q ^ 2)) ^ 2 * (4 * d * e * q ^ 2)⁻¹) * Complex.sin (2 * Complex.arctan (q * v)) ^ 2 =
        (d + e * v ^ 2) * (a * e + c * d * v ^ 2) * (d * e * (a * (1 + q ^ 2 * v ^ 2) ^ 2))⁻¹ := fun v hv => by
    have hQ := Complex.slitPlane_ne_zero hv
    rw [sin_two_arctan (by rwa [w]), w, hc]
    field_simp
    ring
  have hd : ∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 * (4 * d * e * q ^ 2)⁻¹))
      (2 * Complex.arctan (q * v)) (2⁻¹ + -(b * (4 * a * q ^ 2)⁻¹)) := h.mono fun v hv =>
    ⟨hM v hv.1 ▸ hv.2.2.1, hN v hv.1 ▸ hv.2.2.2, fun h => (h.elim
      (fun h => hn (by
        field_simp at h
        have : (e + d * q ^ 2) ^ 2 = 0 := by linear_combination -h
        exact pow_eq_zero_iff two_ne_zero |>.1 this)) fun h => h.elim
      (fun h => hm (by field_simp at h; linear_combination -(1 / 2) * h))
      fun h => hnm (by
        have h := h.1
        field_simp at h
        rw [hc]
        linear_combination -(1 / 2) * h)).elim⟩
  refine ⟨hd, ?_⟩
  have h0 := h.self_of_nhds
  have Q0 := Complex.slitPlane_ne_zero h0.1
  have S0 := Complex.slitPlane_ne_zero h0.2.1
  have qS := complexSqrt_ne_zero h0.2.1
  have qM := complexSqrt_ne_zero h0.2.2.1
  have hφ : HasDerivAt (fun v => 2 * Complex.arctan (q * v)) _ t := (((arctan_complex (y := q * t) (by rw [w]; exact h0.1)).1).comp t
    ((hasDerivAt_id' t).const_mul q)).const_mul 2
  have hP := ampPi_complex (g := fun v => 2 * Complex.arctan (q * v)) hd.self_of_nhds hφ (hM t h0.1) (hN t h0.1)
  have hK := const_factor (t := t) (C := a⁻¹) (K := fun v => (1 + q ^ 2 * v ^ 2) *
        FnC.sqrt ((a + b * v ^ 2 + c * v ^ 4) * (a * (1 + q ^ 2 * v ^ 2) ^ 2)⁻¹) *
          (FnC.sqrt (a + b * v ^ 2 + c * v ^ 4))⁻¹)
    (((by fun_prop : DifferentiableAt ℂ (fun v : ℂ => 1 + q ^ 2 * v ^ 2) t).fun_mul
      (complexSqrt_differentiable (u := fun v => (a + b * v ^ 2 + c * v ^ 4) *
        (a * (1 + q ^ 2 * v ^ 2) ^ 2)⁻¹) h0.2.2.1 ((by fun_prop : DifferentiableAt ℂ
          (fun v : ℂ => a + b * v ^ 2 + c * v ^ 4) t).fun_mul (DifferentiableAt.fun_inv (by fun_prop)
            (mul_ne_zero a0 (pow_ne_zero 2 Q0)))))).fun_mul
      ((complexSqrt_differentiable (u := fun v => a + b * v ^ 2 + c * v ^ 4) h0.2.1 (by fun_prop)).fun_inv qS))
    (h.mono fun v hv => by
      have l1 := Complex.slitPlane_ne_zero hv.1
      have l2 : a + b * v ^ 2 + c * v ^ 4 ≠ 0 := Complex.slitPlane_ne_zero hv.2.1
      simp only [mul_pow, inv_pow, sq]
      generalize a + b * v ^ 2 + c * v ^ 4 = s at l2 ⊢
      field_simp)
    (mul_ne_zero (mul_ne_zero Q0 qM) (inv_ne_zero qS)) hP
  refine (((hT.const_mul (B * d + -(A * e))).mul_const (2 * d * e * p)⁻¹).fun_neg.fun_add
    (hK.const_mul ((B * d + A * e) * (4 * d * e * q)⁻¹))).congr_of_eventuallyEq
      (.of_forall fun v => by ring) |>.congr_deriv ?_
  have hN0 := Complex.slitPlane_ne_zero h0.2.2.2
  have n1 : d + e * t ^ 2 ≠ 0 := fun h => hN0 (by rw [h]; ring)
  have n2 : a * e + c * d * t ^ 2 ≠ 0 := fun h => hN0 (by rw [h]; ring)
  have n3 : e + q ^ 4 * d * t ^ 2 ≠ 0 := fun h => n2 (by rw [hc]; linear_combination a * h)
  rw [w]
  generalize FnC.sqrt ((a + b * t ^ 2 + c * t ^ 4) * (a * (1 + q ^ 2 * t ^ 2) ^ 2)⁻¹) = M at *
  dsimp only at qS ⊢
  generalize FnC.sqrt (a + b * t ^ 2 + c * t ^ 4) = R at *
  subst hB hc
  rw [show a * e + a * q ^ 4 * d * t ^ 2 = a * (e + q ^ 4 * d * t ^ 2) by ring]
  field_simp
  ring

/-! ### The cuts -/

/-- An entire function that is not 0 at 0 has no zeros close to a point, except the point. -/
theorem entire_ne {D : ℂ → ℂ} (hD : Differentiable ℂ D) (h0 : D 0 ≠ 0) (t : ℂ) :
    ∀ᶠ v in 𝓝[≠] t, D v ≠ 0 := by
  refine (hD.analyticAt t).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => h0 ?_
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (f := D) (g := fun _ => 0)
    (fun z _ => hD.analyticAt z) (fun z _ => analyticAt_const) h) 0

/-- A quotient of entire functions with the value 1 at 0 varies, or it is 1. -/
theorem entire_ratio_mixed {N D : ℂ → ℂ} (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (h0 : N 0 = D 0) (hD0 : D 0 ≠ 0) (ht : D t ≠ 0) :
    Varies t (fun v => N v * (D v)⁻¹) ∨ ∀ᶠ v in 𝓝 t, N v * (D v)⁻¹ ∈ Complex.slitPlane := by
  have hD' : ∀ᶠ v in 𝓝 t, D v ≠ 0 := hD.continuous.continuousAt.eventually_ne ht
  have hf : AnalyticAt ℂ (fun v => N v * (D v)⁻¹) t :=
    (hN.analyticAt t).mul ((hD.analyticAt t).inv ht)
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => N v * (D v)⁻¹) (deriv (fun v => N v * (D v)⁻¹) v) v :=
    hD'.mono fun v hv => ((hN v).fun_mul ((hD v).fun_inv hv)).hasDerivAt
  rcases hf.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
  · refine .inr ?_
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hd.and hD'))
    have hc : ∀ v ∈ Metric.ball t r, N v * (D v)⁻¹ = N t * (D t)⁻¹ := fun v hv =>
      (convex_ball t r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun z hz => (hr z hz).2.1.differentiableAt.differentiableWithinAt)
        (fun z hz => by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
          have := (hr z hz).2.1.hasFDerivAt.fderiv
          rw [this, (hr z hz).1]; simp) hv (Metric.mem_ball_self r0)
    have hz : N = fun v => N t * (D t)⁻¹ * D v :=
      AnalyticOnNhd.eq_of_eventuallyEq (z₀ := t) (fun z _ => hN.analyticAt z)
        (fun z _ => analyticAt_const.mul (hD.analyticAt z))
        (Metric.eventually_nhds_iff_ball.2 ⟨r, r0, fun v hv => by
          dsimp only
          rw [← hc v hv, mul_assoc, inv_mul_cancel₀ (hr v hv).2.2, mul_one]⟩)
    have h1 : N t * (D t)⁻¹ = 1 := by
      have := congrFun hz 0
      rw [h0] at this
      exact mul_right_cancel₀ hD0 (by rw [← this, one_mul])
    refine Metric.eventually_nhds_iff_ball.2 ⟨r, r0, fun v hv => ?_⟩
    rw [hc v hv, h1]; exact Complex.one_mem_slitPlane
  · exact .inl ⟨_, (hd.filter_mono nhdsWithin_le_nhds).and h⟩

/-- `cutThin_mixed` where the terms of the cuts may have no value at the point itself. -/
theorem cutThin_near {E : Ext ℂ} {x : String} {cs : List Cond} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ, (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) →
      ∀ t : ℂ, ∀ᶠ s in 𝓝[≠] t, ∀ e ∈ es,
        (∀ᶠ v in 𝓝 s, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env x v) e) ∧
        (Varies s (fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env x v) e) ∨
        ∀ᶠ v in 𝓝 s, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env x v) e ∈ Complex.slitPlane)) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es := by
  intro env hc
  induction es with
  | nil => exact fun t ht => (eventually_eventually_nhds.2 ht).frequently
  | cons e es ih =>
    intro t ht
    have h1 := ih (fun env hc t => (h env hc t).mono fun s hs e he => hs e (List.mem_cons_of_mem _ he)) t ht
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s₀, hsU₀, hs₀⟩ := frequently_nhds_iff.1 h1 U hU hUo
    have hU₀ : ∀ᶠ s in 𝓝 s₀, s ∈ U := hUo.mem_nhds hsU₀
    obtain ⟨s, ⟨hsU, hs⟩, hp⟩ := (((hU₀.and hs₀.eventually_nhds).filter_mono nhdsWithin_le_nhds).and
      (h env hc s₀)).exists
    have hF := hs.mono fun v hv => ((definedF_cutAway_complex F es).1 hv).1
    obtain ⟨hd, h2⟩ := hp e List.mem_cons_self
    have h3 : ∃ᶠ q in 𝓝 s, ∀ᶠ v in 𝓝 q, evalF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env x v) e ∈ Complex.slitPlane :=
      h2.elim (·.frequently_slitPlane) fun h => (eventually_eventually_nhds.2 h).frequently
    obtain ⟨q, hq, hqU, hqs, hqd⟩ := (h3.and_eventually (Filter.Eventually.and (hUo.mem_nhds hsU)
      ((eventually_eventually_nhds.2 hs).and (eventually_eventually_nhds.2 hd)))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hq, hqs, hqd] with v h4 h5 h6
    refine (definedF_cutAway_complex F (e :: es)).2
      ⟨((definedF_cutAway_complex F es).1 h5).1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h6, h4⟩
    · exact ((definedF_cutAway_complex F es).1 h5).2 a ha

/-! ### The root term -/

/-- `y = p v / √S`: its derivative and `1 + y²`. -/
theorem quartic_quotient {a b c p : ℂ} {S : ℂ → ℂ} (hS : ∀ v, S v = a + b * v ^ 2 + c * v ^ 4)
    (hs : S t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => p * v * (FnC.sqrt (S v))⁻¹) (p * (a - c * t ^ 4) * (S t * FnC.sqrt (S t))⁻¹) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have q := complexSqrt_ne_zero hs
  have hd : HasDerivAt S (b * (2 * t) + c * (4 * t ^ 3)) t := by
    rw [show S = fun v => a + b * v ^ 2 + c * v ^ 4 from funext hS]
    have := (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a |>.fun_add
      (((hasDerivAt_id' t).fun_pow 4).const_mul c)
    simpa using this
  have h1 := (complexSqrt_differentiable hs hd.differentiableAt).hasDerivAt
  have h2 : 2 * FnC.sqrt (S t) * deriv (fun v => FnC.sqrt (S v)) t = b * (2 * t) + c * (4 * t ^ 3) := by
    have := (h1.fun_pow 2).congr_of_eventuallyEq (.of_forall fun v => (sq (S v)).symm)
    simpa using this.unique hd
  refine (((hasDerivAt_id' t).const_mul p).fun_mul (h1.fun_inv q)).congr_deriv ?_
  have h3 := sq (S t)
  rw [hS t] at h3
  rw [show S t * FnC.sqrt (S t) = FnC.sqrt (S t) ^ 3 by rw [pow_succ, sq]]
  generalize deriv (fun v => FnC.sqrt (S v)) t = r at *
  rw [hS t] at *
  generalize FnC.sqrt (a + b * t ^ 2 + c * t ^ 4) = R at *
  field_simp
  linear_combination -(p * t / 2) * h2 + p * h3

/-- The term with arctan. -/
theorem quartic_arctan {a b c d e p : ℂ} {S : ℂ → ℂ} (hS : ∀ v, S v = a + b * v ^ 2 + c * v ^ 4)
    (d0 : d ≠ 0) (e0 : e ≠ 0) (hp : p ^ 2 = -b + c * d * e⁻¹ + a * e * d⁻¹)
    (hs : S t ∈ Complex.slitPlane)
    (h : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * S t)⁻¹ ∈ Complex.slitPlane) :
    1 + (p * t * (FnC.sqrt (S t))⁻¹) ^ 2 ∈ Complex.slitPlane ∧
    HasDerivAt (fun v => Complex.arctan (p * v * (FnC.sqrt (S v))⁻¹)) (p * (a - c * t ^ 4) * (d * e) *
      (FnC.sqrt (S t) * ((d + e * t ^ 2) * (a * e + c * d * t ^ 2)))⁻¹) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have q := complexSqrt_ne_zero hs
  have s0 := Complex.slitPlane_ne_zero hs
  have n0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h)
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have e1 : 1 + (p * t * (FnC.sqrt (S t))⁻¹) ^ 2 =
      (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * S t)⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow, sq, hp]
    field_simp
    rw [hS]; ring
  refine ⟨e1 ▸ h, ((arctan_complex (e1 ▸ h)).1.comp t (quartic_quotient hS hs)).congr_deriv ?_⟩
  rw [e1]
  field_simp

/-- The term with arctanh. -/
theorem quartic_arctanh {a b c d e p : ℂ} {S : ℂ → ℂ} (hS : ∀ v, S v = a + b * v ^ 2 + c * v ^ 4)
    (d0 : d ≠ 0) (e0 : e ≠ 0) (hp : p ^ 2 = b + -(c * d * e⁻¹) + -(a * e * d⁻¹))
    (hs : S t ∈ Complex.slitPlane)
    (h : (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * S t)⁻¹ ∈ Complex.slitPlane) :
    (1 + p * t * (FnC.sqrt (S t))⁻¹ ∈ Complex.slitPlane ∧
      1 - p * t * (FnC.sqrt (S t))⁻¹ ∈ Complex.slitPlane) ∧
    HasDerivAt (fun v => FnC.arctanh (p * v * (FnC.sqrt (S v))⁻¹)) (p * (a - c * t ^ 4) * (d * e) *
      (FnC.sqrt (S t) * ((d + e * t ^ 2) * (a * e + c * d * t ^ 2)))⁻¹) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have q := complexSqrt_ne_zero hs
  have s0 := Complex.slitPlane_ne_zero hs
  have n0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h)
  have n1 := left_ne_zero_of_mul n0
  have n2 := right_ne_zero_of_mul n0
  have e1 : 1 - (p * t * (FnC.sqrt (S t))⁻¹) ^ 2 =
      (d + e * t ^ 2) * (a * e + c * d * t ^ 2) * (d * e * S t)⁻¹ := by
    rw [mul_pow, mul_pow, inv_pow, sq, hp]
    field_simp
    rw [hS]; ring
  have one : (Interp.complex.withExt .none).lt 0 1 := ⟨rfl, by simp, by simp⟩
  have hy := (SlitCalc.complex .none).mul 1 1 (p * t * (FnC.sqrt (S t))⁻¹) one one (rootOK_complex.2 (by
    rw [← e1] at h; convert h using 1; ring))
  simp only [rootOK_complex, one_mul] at hy
  refine ⟨⟨hy.2.1, hy.1⟩, (HasDerivAt.comp (h₂ := FnC.arctanh)
    (h := fun v => p * v * (FnC.sqrt (S v))⁻¹) t (InvCalc.complex.arctanh _ ⟨hy.2.1, hy.1⟩)
    (quartic_quotient hS hs)).congr_deriv ?_⟩
  rw [e1]
  field_simp

/-- `y ≠ ±i` where `1 + y²` is off the cut. -/
theorem ne_I_of_slit {y : ℂ} (h : 1 + y ^ 2 ∈ Complex.slitPlane) : ¬y = Complex.I ∧ ¬y = -Complex.I := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;> simp [h0] at h

/-- `quarticPi_complex` in the parameters of the rules, with `q = √(B/A)`. -/
theorem quarticPi_form {A B a b c d e p n m : ℂ} {S T M : ℂ → ℂ}
    (hS : ∀ v, S v = a + b * v ^ 2 + c * v ^ 4) (hc : c * A ^ 2 + -(a * B ^ 2) = 0)
    (A0 : A ≠ 0) (B0 : B ≠ 0) (a0 : a ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0) (p0 : p ≠ 0)
    (hcd : c * d ^ 2 + -(a * e ^ 2) ≠ 0) (hbA : b * A + 2 * a * B ≠ 0)
    (hnm : c * d ^ 2 + -(b * d * e) + a * e ^ 2 ≠ 0)
    (hn : n = -((B * d + -(A * e)) ^ 2 * (4 * d * e * A * B)⁻¹)) (hm : m = 2⁻¹ + -(b * A * (4 * a * B)⁻¹))
    (hM : ∀ v, M v = S v * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹)
    (h : ∀ᶠ v in 𝓝 t, 1 + B * A⁻¹ * v ^ 2 ∈ Complex.slitPlane ∧ S v ∈ Complex.slitPlane ∧
      M v ∈ Complex.slitPlane ∧ (d + e * v ^ 2) * (a * e + c * d * v ^ 2) *
        (d * e * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2))⁻¹ ∈ Complex.slitPlane)
    (hT : HasDerivAt T (p * (a - c * t ^ 4) * (d * e) *
      (FnC.sqrt (S t) * ((d + e * t ^ 2) * (a * e + c * d * t ^ 2)))⁻¹) t) :
    (∀ᶠ v in 𝓝 t, ¬FnC.sqrt (B * A⁻¹) * v = Complex.I ∧ ¬FnC.sqrt (B * A⁻¹) * v = -Complex.I) ∧
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (2 * Complex.arctan (FnC.sqrt (B * A⁻¹) * v)) m) ∧
    HasDerivAt (fun v => -((B * d + -(A * e)) * T v * (2 * d * e * p)⁻¹) +
      (B * d + A * e) * (4 * d * e * FnC.sqrt (B * A⁻¹))⁻¹ * ((1 + B * A⁻¹ * v ^ 2) *
        FnC.sqrt (M v) * (FnC.sqrt (S v))⁻¹) *
          complexEllipticPi n (2 * Complex.arctan (FnC.sqrt (B * A⁻¹) * v)) m)
      ((A + B * t ^ 2) * ((d + e * t ^ 2) * FnC.sqrt (S t))⁻¹) t := by
  have hq : FnC.sqrt (B * A⁻¹) ^ 2 = B * A⁻¹ := by simp [FnC.sqrt]
  have q0 : FnC.sqrt (B * A⁻¹) ≠ 0 := fun h0 => mul_ne_zero B0 (inv_ne_zero A0) (by rw [← hq, h0]; ring)
  obtain rfl : M = fun v => S v * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ := funext hM
  have hc' : c = a * FnC.sqrt (B * A⁻¹) ^ 4 := by
    rw [show FnC.sqrt (B * A⁻¹) ^ 4 = (FnC.sqrt (B * A⁻¹) ^ 2) ^ 2 by ring, hq]
    field_simp; linear_combination hc
  have k0 : (B * d + A * e) * (B * d + -(A * e)) ≠ 0 := fun h0 => hcd (by
    refine (mul_eq_zero.1 (?_ : (c * d ^ 2 + -(a * e ^ 2)) * A ^ 2 = 0)).resolve_right (pow_ne_zero 2 A0)
    linear_combination a * h0 + d ^ 2 * hc)
  have k1 := left_ne_zero_of_mul k0
  have k2 : e + d * FnC.sqrt (B * A⁻¹) ^ 2 ≠ 0 := fun h0 => k1 (by
    rw [hq] at h0; field_simp at h0; linear_combination h0)
  have k3 : b + 2 * a * FnC.sqrt (B * A⁻¹) ^ 2 ≠ 0 := fun h0 => hbA (by
    rw [hq] at h0; field_simp at h0; linear_combination h0)
  have e1 : n = -((e + -(d * FnC.sqrt (B * A⁻¹) ^ 2)) ^ 2 * (4 * d * e * FnC.sqrt (B * A⁻¹) ^ 2)⁻¹) := by
    rw [hn, hq]; field_simp; ring
  have e2 : m = 2⁻¹ + -(b * (4 * a * FnC.sqrt (B * A⁻¹) ^ 2)⁻¹) := by
    rw [hm, hq]; field_simp
  have e3 : B = A * FnC.sqrt (B * A⁻¹) ^ 2 := by rw [hq]; field_simp
  obtain ⟨g1, g2⟩ := quarticPi_complex hS hc' e3 a0 d0 e0 q0 p0 k1 k2 k3 hnm
    (h.mono fun v hv => by rw [hq]; exact hv) hT
  rw [← e1, ← e2] at g1 g2
  simp only [hq] at g2
  exact ⟨h.mono fun v hv => ne_I_of_slit (by rw [mul_pow, hq]; exact hv.1), g1, g2⟩

/-- The cuts of the six rules. -/
theorem quartic_cuts {A B a b c d e : ℂ} (A0 : A ≠ 0) (B0 : B ≠ 0) (a0 : a ≠ 0) (d0 : d ≠ 0) (e0 : e ≠ 0)
    (t : ℂ) : ∀ᶠ s in 𝓝[≠] t, (∀ᶠ v in 𝓝 s, 1 + B * A⁻¹ * v ^ 2 ≠ 0 ∧ a + b * v ^ 2 + c * v ^ 4 ≠ 0) ∧
      Varies s (fun v => 1 + B * A⁻¹ * v ^ 2) ∧
      (Varies s (fun v => (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹) ∨
        ∀ᶠ v in 𝓝 s, (a + b * v ^ 2 + c * v ^ 4) * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)⁻¹ ∈ Complex.slitPlane) ∧
      (Varies s (fun v => (d + e * v ^ 2) * (a * e + c * d * v ^ 2) * (d * e * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2))⁻¹) ∨
        ∀ᶠ v in 𝓝 s, (d + e * v ^ 2) * (a * e + c * d * v ^ 2) * (d * e * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2))⁻¹ ∈
          Complex.slitPlane) ∧
      (Varies s (fun v => (d + e * v ^ 2) * (a * e + c * d * v ^ 2) * (d * e * (a + b * v ^ 2 + c * v ^ 4))⁻¹) ∨
        ∀ᶠ v in 𝓝 s, (d + e * v ^ 2) * (a * e + c * d * v ^ 2) * (d * e * (a + b * v ^ 2 + c * v ^ 4))⁻¹ ∈
          Complex.slitPlane) := by
  have hQ : Differentiable ℂ fun v : ℂ => 1 + B * A⁻¹ * v ^ 2 := by fun_prop
  have hS : Differentiable ℂ fun v : ℂ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
  filter_upwards [entire_ne hQ (by simp) t, entire_ne hS (by simpa using a0) t] with s h1 h2
  exact ⟨(hQ.continuous.continuousAt.eventually_ne h1).and (hS.continuous.continuousAt.eventually_ne h2),
    quadratic_varies (mul_ne_zero B0 (inv_ne_zero A0)) fun v => rfl,
    entire_ratio_mixed hS (by fun_prop) (by simp) (by simpa using a0) (mul_ne_zero a0 (pow_ne_zero 2 h1)),
    entire_ratio_mixed (D := fun v => d * e * (a * (1 + B * A⁻¹ * v ^ 2) ^ 2)) (by fun_prop) (by fun_prop)
      (by simp; ring) (by simp [a0, d0, e0]) (mul_ne_zero (mul_ne_zero d0 e0) (mul_ne_zero a0 (pow_ne_zero 2 h1))),
    entire_ratio_mixed (D := fun v => d * e * (a + b * v ^ 2 + c * v ^ 4)) (by fun_prop) (by fun_prop)
      (by simp; ring) (by simp [a0, d0, e0]) (mul_ne_zero (mul_ne_zero d0 e0) h2)⟩

end OSR.Toolkit
