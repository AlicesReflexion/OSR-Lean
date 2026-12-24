module

public import OSR.Heads.EllipticPi
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.SlitRoots
public import OSR.Toolkit.Nonconstant

@[expose] public section

/-!
# `EllipticPi` in proofs of rules, over ℂ

The derivative of `Π(n; φ | m)` at the amplitudes `arcsin w` and `arctan w`, where the three
radicands are off the cut `(-∞, 0]`, and results `K Π(n; φ | m)` whose factor `K` is constant near
each point. `holdsFX_offCut_plain` is for rules that leave out the cuts of all square roots and
inverse functions in the result, and `cutThin_mixed` also takes an expression that is constant for
some parameters.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology Heads

/-! ### Rules with cuts -/

/-- A function that varies near `t` is off the cut near points as close to `t` as one likes. -/
theorem Varies.frequently_slitPlane {t : ℂ} {f : ℂ → ℂ} (h : Varies t f) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, f v ∈ Complex.slitPlane := by
  obtain ⟨f', hf⟩ := h
  refine frequently_nhds_iff.2 fun U hU hUo => ?_
  have h1 : ∀ᶠ p in 𝓝[≠] t, p ∈ U ∧ ∀ᶠ v in 𝓝 p, HasDerivAt f (f' v) v ∧ f' v ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hU), eventually_eventually_nhdsWithin.2 hf,
      self_mem_nhdsWithin] with p h2 h3 h4
    rw [isOpen_compl_singleton.nhdsWithin_eq h4] at h3
    exact ⟨h2, h3⟩
  obtain ⟨p, hpU, hp⟩ := h1.exists
  obtain ⟨q, hq, hqU, hqd⟩ := ((OSR.Toolkit.frequently_slitPlane hp.self_of_nhds.1
    hp.self_of_nhds.2).and_eventually (Filter.Eventually.and (hUo.mem_nhds hpU) hp)).exists
  exact ⟨q, hqU, hqd.1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hq)⟩

/-- `cutThin_of_varies`, also for expressions that are off the cut because they are constant. -/
theorem cutThin_mixed {E : Ext ℂ} {x : String} {cs : List Cond} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env x v) F) → ∀ e ∈ es,
          (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env x v) e) ∧
          ((Varies t fun v => evalF (Interp.complex.withExt E)
            (PowerExt.complexWith E) (Function.update env x v) e) ∨
            ∀ᶠ v in 𝓝 t, evalF (Interp.complex.withExt E)
              (PowerExt.complexWith E) (Function.update env x v) e ∈ Complex.slitPlane)) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es := by
  intro env hc
  induction es with
  | nil => exact fun t ht => (eventually_eventually_nhds.2 ht).frequently
  | cons e es ih =>
    intro t ht
    have h1 := ih (fun env hc t ht e he => h env hc t ht e (List.mem_cons_of_mem _ he)) t ht
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s, hsU, hs⟩ := frequently_nhds_iff.1 h1 U hU hUo
    have hF := hs.mono fun v hv => ((definedF_cutAway_complex F es).1 hv).1
    obtain ⟨hd, h2⟩ := h env hc s hF e List.mem_cons_self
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

/-- `A + B v²` with `B ≠ 0` varies. -/
theorem quadratic_varies {t A B : ℂ} (hB : B ≠ 0) {f : ℂ → ℂ} (h : ∀ v, f v = A + B * v ^ 2) :
    Varies t f :=
  (((Varies.sq t).const_mul hB).const_add A).congr h

/-- `c (p + q v²) / (p (c + d v²))` varies, or it is 1. -/
theorem quadratics_mixed {t c d p q : ℂ} (hc : c ≠ 0) (hp : p ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, c + d * v ^ 2 ≠ 0) {f : ℂ → ℂ}
    (h : ∀ v, f v = c * (p + q * v ^ 2) * ((c + d * v ^ 2)⁻¹ * p⁻¹)) :
    Varies t f ∨ ∀ᶠ v in 𝓝 t, f v ∈ Complex.slitPlane := by
  by_cases h0 : q * c + -(p * d) = 0
  · refine .inr (hd.mono fun v hv => ?_)
    have : c * (p + q * v ^ 2) * ((c + d * v ^ 2)⁻¹ * p⁻¹) = 1 := by
      rw [← mul_inv, ← div_eq_mul_inv, div_eq_one_iff_eq (mul_ne_zero hv hp)]
      linear_combination v ^ 2 * h0
    rw [h, this]
    exact Complex.one_mem_slitPlane
  · exact .inl ((Varies.quadratic_ratio hp hc h0 hd).congr fun v => by rw [h, mul_inv]; ring)

/-- `c + d v²` has no zero near a point where its root has a value all around. -/
theorem quadratic_slit {t c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, c + d * v ^ 2 ∈ Complex.slitPlane ∨ c + d * v ^ 2 = 0) :
    ∀ᶠ v in 𝓝 t, c + d * v ^ 2 ∈ Complex.slitPlane := by
  refine h.eventually_nhds.mono fun s hs => hs.self_of_nhds.resolve_right fun h0 => ?_
  have hs0 : s ≠ 0 := by rintro rfl; simp [hc] at h0
  refine (EllipticRoot.complex .none).radicand_ne (f := fun v => c + d * v ^ 2) (t := s)
    ((((hasStrictDerivAt_id s).fun_pow 2).const_mul d).const_add c) ?_
    (hs.mono fun v hv => ⟨intValue?_two_complex, hv⟩) h0
  simp [hd, hs0]

/-- `sin (e + f v)` varies. -/
theorem sine_varies {e f : ℂ} (hf : f ≠ 0) (t : ℂ) :
    Varies t fun v => Complex.sin (e + f * v) := by
  have hs : ∀ v, HasDerivAt (fun v => Complex.sin (e + f * v)) (Complex.cos (e + f * v) * f) v :=
    fun v => (Complex.hasDerivAt_sin _).comp v (by simpa using ((hasDerivAt_id v).const_mul f).const_add e)
  have hc : ∀ v, HasDerivAt (fun v => Complex.cos (e + f * v)) (-Complex.sin (e + f * v) * f) v :=
    fun v => (Complex.hasDerivAt_cos _).comp v (by simpa using ((hasDerivAt_id v).const_mul f).const_add e)
  refine Varies.of_nonconstant (.of_forall fun v => (hs v).differentiableAt) fun h => ?_
  have h1 : ∀ᶠ v in 𝓝 t, Complex.cos (e + f * v) = 0 := h.eventually_nhds.mono fun v hv => by
    simpa [hf] using (hs v).unique ((hasDerivAt_const v _).congr_of_eventuallyEq hv)
  have h2 : Complex.sin (e + f * t) = 0 := by
    simpa [hf] using (hc t).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h1)
  simpa [h2, h1.self_of_nhds] using Complex.sin_sq_add_cos_sq (e + f * t)

/-- `arcsin` is odd off its cuts. -/
theorem complexArcsin_neg {z : ℂ} (hz : 1 - z ^ 2 ∈ Complex.slitPlane) :
    FnC.arcsin (-z) = -FnC.arcsin z := by
  have h2 : FnC.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := by simp [FnC.sqrt]
  have hr := complexSqrt_re hz
  have h1 : (Complex.I * z + FnC.sqrt (1 - z ^ 2)) * (Complex.I * -z + FnC.sqrt (1 - z ^ 2)) = 1 := by
    linear_combination h2 - z ^ 2 * Complex.I_sq
  have h0 := left_ne_zero_of_mul_eq_one h1
  have ha : (Complex.I * z + FnC.sqrt (1 - z ^ 2)).arg ≠ Real.pi := fun h => by
    obtain ⟨p, q⟩ := Complex.arg_eq_pi_iff.1 h
    have e : Complex.I * -z + FnC.sqrt (1 - z ^ 2) = (Complex.I * z + FnC.sqrt (1 - z ^ 2))⁻¹ :=
      eq_inv_of_mul_eq_one_right h1
    have r : (Complex.I * -z + FnC.sqrt (1 - z ^ 2)).re < 0 := by
      rw [e, Complex.inv_re]
      exact div_neg_of_neg_of_pos p (Complex.normSq_pos.2 h0)
    simp only [Complex.add_re, mul_neg, Complex.neg_re] at p r
    linarith
  unfold FnC.arcsin
  rw [neg_sq, eq_inv_of_mul_eq_one_right h1, Complex.log_inv _ ha]
  ring

/-- **A rule off the cuts of its result**, from a proof in the interpretation itself. -/
theorem holdsFX_offCut_plain {hs : List HeadSem} {r : CRule} (hsh : r.shape = .antideriv)
    (hex : r.excluded = []) (hne : r.offCutComplex ≠ [])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, CondF (Interp.complex.withExt E) (PowerExt.complexWith E) env c) →
      ∀ t : ℂ, (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex, evalF (Interp.complex.withExt E)
        (PowerExt.complexWith E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      (∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env r.x v) r.result)
          (evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env r.x t) r.body) t) :
    r.HoldsFX hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · exact absurd hes hne
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [CRule.HoldsShapeF, CRule.offCut, hex, CRule.HoldsShapeOfF, hsh]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env hc t (ht'.mono fun v hv => hv.1)
    (ht'.mono fun v hv e he => (hv.2 e he).2)
  exact ⟨h3, by simpa only [evalF_cutAway] using h4⟩

/-! ### The head -/

theorem ReadsPi.complex {E : Ext ℂ} (hE : E.Admits HeadSem.complex [Heads.ellipticPi])
    (n φ m : ℂ) :
    E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = complexEllipticPi n φ m ∧
      (E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ ComplexEllipticPiDomain n φ m) := by
  have h := hE Heads.ellipticPi (by simp) _ rfl
  simp only [Ext.Gives, Heads.ellipticPi] at h
  exact h [n, φ, m]

theorem ellipticPi_supported_complex : Supported HeadSem.complex [Heads.ellipticPi] := by
  simp [Supported, Heads.ellipticPi]

/-! ### Conditions and radicands -/

/-- What `0 < u` says over ℂ. -/
theorem exists_pos_of_lt {u : ℂ} (h : u.im = 0) (h0 : 0 < u.re) : ∃ r : ℝ, 0 < r ∧ u = r :=
  ⟨u.re, h0, Complex.ext rfl (by simpa using h)⟩

/-- A radicand under a root that is not zero. -/
theorem slit_of_sqrt_ne {u : ℂ} (h : u ∈ Complex.slitPlane ∨ u = 0) (h0 : FnC.sqrt u ≠ 0) :
    u ∈ Complex.slitPlane :=
  h.resolve_right fun h => h0 (by simp [h, FnC.sqrt])

theorem complexSqrt_ne_zero {u : ℂ} (h : u ∈ Complex.slitPlane) : FnC.sqrt u ≠ 0 := fun h0 =>
  Complex.slitPlane_ne_zero h ((complexSqrt_eq_zero u).1 h0)

theorem ofReal_slit {r : ℝ} (h : 0 < r) : (r : ℂ) ∈ Complex.slitPlane :=
  Complex.ofReal_mem_slitPlane.2 h

/-- A positive factor of a radicand. -/
theorem slit_scale {r : ℝ} {u v : ℂ} (hr : 0 < r) (h : v = r * u) (hv : v ∈ Complex.slitPlane) :
    u ∈ Complex.slitPlane ∧ FnC.sqrt v = FnC.sqrt r * FnC.sqrt u := by
  have h1 := RootOK.of_mul (EllipticRoot.complex .none) (c := (r : ℂ)) (u := u) (v := v)
    ⟨rfl, by simp, by simpa using hr⟩ h (rootOK_complex.2 hv)
  exact ⟨rootOK_complex.1 h1.1, h1.2⟩

/-! ### Amplitudes -/

variable {n m t w' : ℂ} {w : ℂ → ℂ}

/-- The derivative at any amplitude `g`. -/
theorem ampPi_complex {g : ℂ → ℂ} {g' S N : ℂ} (hd : ComplexEllipticPiDomain n (g t) m)
    (hg : HasDerivAt g g' t) (hS : 1 - m * Complex.sin (g t) ^ 2 = S)
    (hN : 1 - n * Complex.sin (g t) ^ 2 = N) :
    HasDerivAt (fun v => complexEllipticPi n (g v) m) ((N * FnC.sqrt S)⁻¹ * g') t := by
  subst hS hN
  exact (hasDerivAt_complexEllipticPi hd).comp t hg

theorem arcsin_strip {y : ℂ} (h : 1 - y ^ 2 ∈ Complex.slitPlane) :
    |(FnC.arcsin y).re| < Real.pi / 2 := by
  have h1 := rootOK_complex (E := .none).2 h
  have h2 : RootOK (Interp.complex.withExt .none) (1 - 1 * y ^ 2) := by rwa [one_mul]
  exact ((EllipticCalc.complex .none).dom_arcsin y 1 h1.1 h1.2 h2.1 h2.2).2 rfl

theorem arctan_complex {y : ℂ} (h : 1 + y ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt Complex.arctan (1 + y ^ 2)⁻¹ y ∧
      Complex.cos (Complex.arctan y) = (FnC.sqrt (1 + y ^ 2))⁻¹ := by
  have h1 := rootOK_complex (E := .none).2 h
  refine ⟨((EllipticCalc.complex .none).arctan y h1.1 h1.2).2,
    Eq.trans ?_ ((EllipticCalc.complex .none).half_arctan y h1.1 h1.2)⟩
  have h2 := Complex.cos_two_mul (2⁻¹ * Complex.arctan y)
  rw [show 2 * (2⁻¹ * Complex.arctan y) = Complex.arctan y by ring] at h2
  change _ = 1 - 2 * Complex.sin (2⁻¹ * Complex.arctan y) ^ 2
  linear_combination h2 + 2 * Complex.sin_sq_add_cos_sq (2⁻¹ * Complex.arctan y)

/-- The amplitude `arcsin w`. -/
theorem arcsinPi_complex (h : ∀ᶠ v in 𝓝 t, 1 - w v ^ 2 ∈ Complex.slitPlane ∧
      1 - m * w v ^ 2 ∈ Complex.slitPlane ∧ 1 - n * w v ^ 2 ∈ Complex.slitPlane)
    (hw : HasDerivAt w w' t) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (FnC.arcsin (w v)) m) ∧
      HasDerivAt (fun v => complexEllipticPi n (FnC.arcsin (w v)) m)
        (((1 - n * w t ^ 2) * FnC.sqrt (1 - m * w t ^ 2))⁻¹ *
          ((FnC.sqrt (1 - w t ^ 2))⁻¹ * w')) t := by
  have hs : ∀ v, 1 - w v ^ 2 ∈ Complex.slitPlane → Complex.sin (FnC.arcsin (w v)) = w v :=
    fun v hv => InvValues.complex.sin_arcsin _ hv
  have hd : ∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (FnC.arcsin (w v)) m := h.mono fun v hv =>
    ⟨by rw [hs v hv.1]; exact hv.2.1, by rw [hs v hv.1]; exact hv.2.2, fun _ => arcsin_strip hv.1⟩
  have h0 := h.self_of_nhds.1
  refine ⟨hd, ampPi_complex hd.self_of_nhds
    ((InvCalc.complex.arcsin _ h0 (Complex.slitPlane_ne_zero h0)).comp t hw) ?_ ?_⟩ <;> rw [hs t h0]

theorem cos_arctan_complex {y : ℂ} (h : 1 + y ^ 2 ∈ Complex.slitPlane) :
    Complex.sin (Complex.arctan y) ^ 2 = y ^ 2 / (1 + y ^ 2) ∧
      |(Complex.arctan y).re| < Real.pi / 2 := by
  have h1 := (arctan_complex h).2
  have h0 := Complex.slitPlane_ne_zero h
  have hq : FnC.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := by simp [FnC.sqrt]
  refine ⟨?_, ?_⟩
  · have h2 := Complex.sin_sq_add_cos_sq (Complex.arctan y)
    rw [h1, inv_pow, hq] at h2
    rw [eq_div_iff h0]
    field_simp at h2
    linear_combination h2
  · have hre : (Complex.arctan y).re = Complex.arg ((1 + y * Complex.I) / (1 - y * Complex.I)) / 2 := by
      rw [Complex.arctan, show ∀ z : ℂ, -Complex.I / 2 * z = -Complex.I * z / 2 from fun z => by ring]
      simp [Complex.log_im]
    have h2 := Complex.neg_pi_lt_arg ((1 + y * Complex.I) / (1 - y * Complex.I))
    have h3 := Complex.arg_le_pi ((1 + y * Complex.I) / (1 - y * Complex.I))
    refine abs_lt.2 ⟨by linarith, lt_of_le_of_ne (by linarith) fun h4 => ?_⟩
    have h5 : 0 < (Complex.cos (Complex.arctan y)).re := by
      rw [h1, Complex.inv_re]
      have := sqrt_pos_re h
      exact div_pos this (Complex.normSq_pos.2 fun h => by simp [h] at this)
    rw [Complex.cos_eq, h4] at h5
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh] at h5

/-- The amplitude `arctan w`. -/
theorem arctanPi_complex {M N : ℂ → ℂ} (h : ∀ᶠ v in 𝓝 t, 1 + w v ^ 2 ∈ Complex.slitPlane ∧
      M v ∈ Complex.slitPlane ∧ N v ∈ Complex.slitPlane)
    (hM : ∀ v, 1 + w v ^ 2 ≠ 0 → M v = 1 - m * (w v ^ 2 / (1 + w v ^ 2)))
    (hN : ∀ v, 1 + w v ^ 2 ≠ 0 → N v = 1 - n * (w v ^ 2 / (1 + w v ^ 2)))
    (hw : HasDerivAt w w' t) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (Complex.arctan (w v)) m) ∧
      HasDerivAt (fun v => complexEllipticPi n (Complex.arctan (w v)) m)
        ((N t * FnC.sqrt (M t))⁻¹ * ((1 + w t ^ 2)⁻¹ * w')) t := by
  have hs := fun v (hv : 1 + w v ^ 2 ∈ Complex.slitPlane) => (cos_arctan_complex hv).1
  have h1 := fun v (hv : 1 + w v ^ 2 ∈ Complex.slitPlane) => Complex.slitPlane_ne_zero hv
  have hd : ∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (Complex.arctan (w v)) m := h.mono fun v hv =>
    ⟨by rw [hs v hv.1, ← hM v (h1 v hv.1)]; exact hv.2.1,
      by rw [hs v hv.1, ← hN v (h1 v hv.1)]; exact hv.2.2, fun _ => (cos_arctan_complex hv.1).2⟩
  have h0 := h.self_of_nhds.1
  have ha := (arctan_complex h0).1
  refine ⟨hd, ampPi_complex hd.self_of_nhds (ha.comp t hw) ?_ ?_⟩
  · rw [hs t h0, hM t (h1 t h0)]
  · rw [hs t h0, hN t (h1 t h0)]

/-- The amplitude `g v = e + f v`, for characteristic and parameter not 1 and not equal. -/
theorem affinePi_complex {e f : ℂ} {g M N : ℂ → ℂ} (hn : n ≠ 1) (hm : m ≠ 1) (hnm : n ≠ m)
    (hg : ∀ v, g v = e + f * v) (h : ∀ᶠ v in 𝓝 t, M v ∈ Complex.slitPlane ∧ N v ∈ Complex.slitPlane)
    (hM : ∀ v, M v = 1 - m * Complex.sin (g v) ^ 2) (hN : ∀ v, N v = 1 - n * Complex.sin (g v) ^ 2) :
    (∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (g v) m) ∧
      HasDerivAt (fun v => complexEllipticPi n (g v) m) ((N t * FnC.sqrt (M t))⁻¹ * f) t := by
  have hd : ∀ᶠ v in 𝓝 t, ComplexEllipticPiDomain n (g v) m := h.mono fun v hv =>
    ⟨hM v ▸ hv.1, hN v ▸ hv.2, fun h => (h.elim hn fun h => h.elim hm fun h => hnm h.1).elim⟩
  have hgd : HasDerivAt g f t := by
    rw [show g = fun v => e + f * v from funext hg]
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  exact ⟨hd, ampPi_complex hd.self_of_nhds hgd (hM t).symm (hN t).symm⟩

/-! ### Locally constant factors -/

/-- A differentiable function whose square is constant near `t` has derivative zero there. -/
theorem hasDerivAt_zero_of_sq {K : ℂ → ℂ} {C : ℂ} (hK : DifferentiableAt ℂ K t)
    (h : ∀ᶠ v in 𝓝 t, K v ^ 2 = C) (h0 : K t ≠ 0) : HasDerivAt K 0 t := by
  have h1 := hK.hasDerivAt.fun_pow 2
  have h2 := h1.unique ((hasDerivAt_const t C).congr_of_eventuallyEq h)
  have h3 : deriv K t = 0 := by simpa [h0] using h2
  exact h3 ▸ hK.hasDerivAt

/-- `K G` for a factor `K` whose square is constant near `t`. -/
theorem const_factor {K G : ℂ → ℂ} {C G' : ℂ} (hK : DifferentiableAt ℂ K t)
    (h : ∀ᶠ v in 𝓝 t, K v ^ 2 = C) (h0 : K t ≠ 0) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun v => K v * G v) (K t * G') t :=
  ((hasDerivAt_zero_of_sq hK h h0).fun_mul hG).congr_deriv (by ring)

theorem complexSqrt_differentiable {u : ℂ → ℂ} (h : u t ∈ Complex.slitPlane)
    (hu : DifferentiableAt ℂ u t) : DifferentiableAt ℂ (fun v => FnC.sqrt (u v)) t := by
  have := hu.cpow_const (c := (2 : ℂ)⁻¹) h
  simpa only [FnC.sqrt, one_div] using this

end OSR.Toolkit
