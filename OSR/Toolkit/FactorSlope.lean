module

public import OSR.Toolkit.BranchCutBody
public import OSR.Toolkit.LogarithmicDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Locally constant factors of unknown functions

`(a v^m w^n z^q)^p` is a locally constant factor times `v^(m p) w^(n p) z^(q p)`, for differentiable functions
`v`, `w`, and `z`: the factor has the logarithmic derivative 0. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `f(t) ≠ 0`, and `l` is the logarithmic derivative of `f` at `t`. -/
def SlopeAt (f : 𝕜 → 𝕜) (l t : 𝕜) : Prop := f t ≠ 0 ∧ HasDerivAt f (f t * l) t

theorem SlopeAt.of_deriv {f : 𝕜 → 𝕜} {f' t : 𝕜} (h : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    SlopeAt f (f' * (f t)⁻¹) t := ⟨h0, h.congr_deriv (by field_simp)⟩

theorem SlopeAt.mul {f g : 𝕜 → 𝕜} {l m t : 𝕜} (hf : SlopeAt f l t) (hg : SlopeAt g m t) :
    SlopeAt (fun v => f v * g v) (l + m) t :=
  ⟨mul_ne_zero hf.1 hg.1, (hf.2.fun_mul hg.2).congr_deriv (by ring)⟩

theorem SlopeAt.inv {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : SlopeAt f l t) : SlopeAt (fun v => (f v)⁻¹) (-l) t :=
  ⟨inv_ne_zero hf.1, (hf.2.fun_inv hf.1).congr_deriv (by have := hf.1; field_simp)⟩

theorem SlopeAt.const {c : 𝕜} (hc : c ≠ 0) (t : 𝕜) : SlopeAt (fun _ => c) 0 t :=
  ⟨hc, by simpa using hasDerivAt_const t c⟩

theorem SlopeAt.congr {f g : 𝕜 → 𝕜} {l t : 𝕜} (hf : SlopeAt f l t) (h : ∀ᶠ v in 𝓝 t, g v = f v) : SlopeAt g l t :=
  ⟨h.self_of_nhds ▸ hf.1, h.self_of_nhds ▸ hf.2.congr_of_eventuallyEq h⟩

theorem SlopeAt.pow (L : Laws I P) {f : 𝕜 → 𝕜} {l t p : 𝕜} (hf : SlopeAt f l t) (h : P.powDefined (f t) p) :
    SlopeAt (fun v => P.pow (f v) p) (p * l) t := by
  refine ⟨L.alg.ne_zero _ _ h, (L.deriv_pow hf.2 (.inr h)).congr_deriv ?_⟩
  have h0 := hf.1
  rw [show P.pow (f t) (p + -1) = P.pow (f t) p * (f t)⁻¹ by simpa using L.pow.pow_add_int (f t) p (-1) h0]
  field_simp

theorem SlopeAt.congr_slope {f : 𝕜 → 𝕜} {l m t : 𝕜} (hf : SlopeAt f l t) (h : l = m) : SlopeAt f m t := h ▸ hf

theorem SlopeAt.deriv_zero {f : 𝕜 → 𝕜} {l t : 𝕜} (hf : SlopeAt f l t) (hl : l = 0) : HasDerivAt f 0 t := by
  simpa [hl] using hf.2

/-- A power whose exponent is split as `p = e + k` with an integer `k`. -/
theorem Laws.pow_exponent_split (L : Laws I P) {u p e : 𝕜} {k : ℤ} (he : e = p + -1 * k) (h : P.powDefined u p) :
    P.powDefined u e ∧ P.pow u p = P.pow u e * u ^ k := by
  have h1 := L.pow.shift_defined u p (-k) h
  rw [show p + ((-k : ℤ) : 𝕜) = e by rw [he]; push_cast; ring] at h1
  refine ⟨h1, ?_⟩
  rw [← L.pow.pow_add_int _ _ _ (L.pow.ne_zero _ _ h), he]
  congr 1
  ring

/-- `v^(m p) = v^(m e) (v^m)^k` for `p = e + k`. -/
theorem Laws.pow_mul_split (L : Laws I P) {u m p e : 𝕜} {k : ℤ} (he : e = p + -1 * k)
    (hm : P.powDefined u m) (h : P.powDefined u (m * e)) :
    P.powDefined u (m * p) ∧ P.pow u (m * p) = P.pow u (m * e) * P.pow u m ^ k := by
  have h2 := L.alg.mul_int u m k hm
  have h3 := L.alg.add _ _ _ h h2.1
  rw [show m * e + m * k = m * p by rw [he]; ring] at h3
  exact ⟨h3.1, h3.2.trans (by rw [h2.2])⟩

theorem pow_one_zero (L : Laws I P) : P.pow 1 0 = 1 := (L.pow_zero_exponent one_ne_zero).2

/-- The factor of `(a v^m w^n z^q)^p`. -/
theorem Laws.product_factor (L : Laws I P) {U V W Z : 𝕜 → 𝕜} {a m n q p e t lv lw lz : 𝕜} {k : ℤ}
    (he : e = p + -1 * k)
    (hU : ∀ᶠ v in 𝓝 t, U v = a * P.pow (V v) m * P.pow (W v) n * P.pow (Z v) q)
    (hp : P.powDefined (U t) p) (sv : SlopeAt V lv t) (sw : SlopeAt W lw t) (sz : SlopeAt Z lz t)
    (dv : ∀ r, P.powDefined (V t) r) (dw : ∀ r, P.powDefined (W t) r) (dz : ∀ r, P.powDefined (Z t) r) :
    a ≠ 0 ∧ P.powDefined (U t) e ∧
      P.pow (V t) (m * e) * P.pow (W t) (n * e) * P.pow (Z t) (q * e) ≠ 0 ∧
      HasDerivAt (fun v => a ^ k * P.pow (U v) e *
        (P.pow (V v) (m * e) * P.pow (W v) (n * e) * P.pow (Z v) (q * e))⁻¹) 0 t ∧
      a ^ k * P.pow (U t) e * (P.pow (V t) (m * e) * P.pow (W t) (n * e) * P.pow (Z t) (q * e))⁻¹ *
        (P.pow (V t) (m * p) * P.pow (W t) (n * p) * P.pow (Z t) (q * p)) = P.pow (U t) p := by
  obtain ⟨d1, e1⟩ := L.pow_exponent_split he hp
  have U0 := L.pow.ne_zero _ _ hp
  have a0 : a ≠ 0 := by
    rintro rfl
    exact U0 (by rw [hU.self_of_nhds]; ring)
  have sU := ((((SlopeAt.const a0 t).mul (sv.pow L (dv m))).mul (sw.pow L (dw n))).mul (sz.pow L (dz q))).congr hU
  have sD := ((sv.pow L (dv (m * e))).mul (sw.pow L (dw (n * e)))).mul (sz.pow L (dz (q * e)))
  refine ⟨a0, d1, sD.1, (((SlopeAt.const (zpow_ne_zero k a0) t).mul (sU.pow L d1)).mul sD.inv).deriv_zero (by ring), ?_⟩
  have v1 := L.alg.ne_zero _ _ (dv (m * e))
  have w1 := L.alg.ne_zero _ _ (dw (n * e))
  have z1 := L.alg.ne_zero _ _ (dz (q * e))
  rw [e1, (L.pow_mul_split he (dv m) (dv _)).2, (L.pow_mul_split he (dw n) (dw _)).2,
    (L.pow_mul_split he (dz q) (dz _)).2]
  nth_rewrite 3 [hU.self_of_nhds]
  simp only [mul_zpow]
  generalize P.pow (V t) (m * e) = V1 at *
  generalize P.pow (W t) (n * e) = W1 at *
  generalize P.pow (Z t) (q * e) = Z1 at *
  field_simp

end

/-- **A rule `∫ F dx = C ∫ H dx` over ℂ, off the branch cuts of functions that vary.** -/
theorem holdsFX_offCut_factor {hs : List HeadSem} {r : CRule} {C H : Expr} {n : String}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.excluded = [] ∧ r.result = .app2 .mul C (.var n) ∧
      r.integrals = [(n, H)])
    (hn : n ≠ "x" ∧ holeFree [n] C = true) (hc : r.offCutComplex ≠ [])
    (hsup : Supported HeadSem.complex hs)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) r.body) →
      (∀ e ∈ r.offCutComplex, (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) e) ∧
        Varies t fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e) ∧
      ((∀ e ∈ r.offCutComplex, val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) e ∈
          Complex.slitPlane) →
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) H ∧
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) C ∧
        HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) C) 0 t ∧
        val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) C *
          val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) H =
            val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) r.body)) :
    r.HoldsFX hs .complex := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  have L := Laws.complexWith E
  have h := h E hE
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · exact absurd hes hc
  rw [hes] at h
  refine ⟨?_, ?_⟩
  · rw [h2]
    refine cutThin_of_varies fun env hc t hF e' he => ?_
    obtain ⟨d, w⟩ := (h env (L.conds hc) t (hF.mono fun v hv => (L.read _ _).2.1 hv)).1 e' he
    exact ⟨d.mono fun v hv => (L.read _ _).2.2 hv, w.congr fun v => (L.read _ _).1⟩
  · simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h3, h4, h5]
    refine L.reduction_deriv hn fun env hc t hF => ?_
    have hF' := hF.mono fun v hv => (definedF_cutAway_complex r.body (e :: es)).1 ((L.read _ _).2.2 hv)
    obtain ⟨g1, g2, g3, g4⟩ := (h env hc t (hF'.mono fun v hv => (L.read _ _).2.1 hv.1)).2 fun e' he => by
      rw [← (L.read _ _).1]
      exact (hF'.self_of_nhds.2 e' he).2
    refine ⟨⟨g1, trivial⟩, g2, g3, g4.trans ?_⟩
    rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_cutAway]

/-! ### Over ℝ, with absolute values -/

section
variable {E : Ext ℝ}

theorem abs_pow_real {v m : ℝ} (h : (PowerExt.realWith E).powDefined v m) :
    v ≠ 0 ∧ |(PowerExt.realWith E).pow v m| = |v| ^ m := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨h.ne', by rw [abs_of_pos h]; exact abs_of_pos (Real.rpow_pos_of_pos h m)⟩
  · refine ⟨h, ?_⟩
    change |v ^ (k : ℝ)| = _
    rw [Real.rpow_intCast, Real.rpow_intCast, abs_zpow]

theorem powDefined_abs {v : ℝ} (h : v ≠ 0) (r : ℝ) : (PowerExt.realWith E).powDefined |v| r := .inl (abs_pos.2 h)

theorem base_pos_real {u p : ℝ} (hp : ¬∃ k : ℤ, p = k) (h : (PowerExt.realWith E).powDefined u p) : 0 < u :=
  h.resolve_right fun h => hp h.2

/-- `(a v^m w^n z^q)^p = |a|^p |v|^(m p) |w|^(n p) |z|^(q p)` where the base is positive. -/
theorem real_product_factor {a U V W Z m n q r : ℝ} (hU : 0 < U) (h : |U| = |a| * |V| ^ m * |W| ^ n * |Z| ^ q) :
    U ^ r = |a| ^ r * (|V| ^ (m * r) * |W| ^ (n * r) * |Z| ^ (q * r)) := by
  rw [← abs_of_pos hU, h, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg V), ← Real.rpow_mul (abs_nonneg W),
    ← Real.rpow_mul (abs_nonneg Z)]
  ring

theorem abs_one_real : (Interp.real.withExt E).fn .abs 1 = 1 := abs_one

/-- The factor of `(a v^m w^n z^q)^p` with absolute values: it is `|a|^p`. -/
theorem real_factor {a m n q p e t : ℝ} {k : ℤ} {U V W Z : ℝ → ℝ} (he : e = p + -1 * k)
    (h : ∀ᶠ v in 𝓝 t, 0 < U v ∧ V v ≠ 0 ∧ W v ≠ 0 ∧ Z v ≠ 0 ∧ |U v| = |a| * |V v| ^ m * |W v| ^ n * |Z v| ^ q) :
    let A := (Interp.real.withExt E).fn .abs
    let R := (PowerExt.realWith E).pow
    a ≠ 0 ∧ (PowerExt.realWith E).powDefined (U t) e ∧
      R (A (V t)) (m * e) * R (A (W t)) (n * e) * R (A (Z t)) (q * e) ≠ 0 ∧
      HasDerivAt (fun v => R (A a) k * R (U v) e *
        (R (A (V v)) (m * e) * R (A (W v)) (n * e) * R (A (Z v)) (q * e))⁻¹) 0 t ∧
      R (A a) k * R (U t) e * (R (A (V t)) (m * e) * R (A (W t)) (n * e) * R (A (Z t)) (q * e))⁻¹ *
        (R (A (V t)) (m * p) * R (A (W t)) (n * p) * R (A (Z t)) (q * p)) = R (U t) p := by
  intro A R
  obtain ⟨U0, V0, W0, Z0, hU⟩ := h.self_of_nhds
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [abs_zero, zero_mul, zero_mul, zero_mul, abs_eq_zero] at hU
    exact U0.ne' hU
  have D : ∀ v, V v ≠ 0 → W v ≠ 0 → Z v ≠ 0 → |V v| ^ (m * e) * |W v| ^ (n * e) * |Z v| ^ (q * e) ≠ 0 :=
    fun v h1 h2 h3 => by
      have := abs_pos.2 h1
      have := abs_pos.2 h2
      have := abs_pos.2 h3
      positivity
  have hc : ∀ᶠ v in 𝓝 t, |a| ^ (k : ℝ) * U v ^ e * (|V v| ^ (m * e) * |W v| ^ (n * e) * |Z v| ^ (q * e))⁻¹ =
      |a| ^ p := h.mono fun v ⟨h0, h1, h2, h3, hv⟩ => by
    rw [real_product_factor h0 hv, show p = k + e by rw [he]; ring, Real.rpow_add (abs_pos.2 a0)]
    have := D v h1 h2 h3
    field_simp
  refine ⟨a0, .inl U0, D t V0 W0 Z0, (hasDerivAt_const t (|a| ^ p)).congr_of_eventuallyEq hc, ?_⟩
  change |a| ^ (k : ℝ) * U t ^ e * (|V t| ^ (m * e) * |W t| ^ (n * e) * |Z t| ^ (q * e))⁻¹ *
    (|V t| ^ (m * p) * |W t| ^ (n * p) * |Z t| ^ (q * p)) = U t ^ p
  rw [hc.self_of_nhds, real_product_factor U0 hU]

end

end OSR.Toolkit
