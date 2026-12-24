module

public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Locally constant products of powers, from the logarithmic derivatives of the bases

`SlopeAt f l t` says that `f` is not 0 at `t` and has the logarithmic derivative `l` there.  The bases may have absolute values,
as in the forms of rules over ℝ (`SlopeAt.abs`). -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `U^p/Z^r` is locally constant. -/
theorem Laws.deriv_ratio (L : Laws I P) {U Z : 𝕜 → 𝕜} {b c p r t : 𝕜} (hU : SlopeAt U b t) (hZ : SlopeAt Z c t)
    (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r) (h : p * b = r * c) :
    HasDerivAt (fun v => P.pow (U v) p * (P.pow (Z v) r)⁻¹) 0 t :=
  ((hU.pow L dU).mul (hZ.pow L dZ).inv).deriv_zero (by linear_combination h)

/-- `X^q U^p/Z^r` is locally constant. -/
theorem Laws.deriv_mul_ratio (L : Laws I P) {X U Z : 𝕜 → 𝕜} {a b c p q r t : 𝕜} (hX : SlopeAt X a t) (hU : SlopeAt U b t)
    (hZ : SlopeAt Z c t) (dX : P.powDefined (X t) q) (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r)
    (h : q * a + p * b = r * c) :
    HasDerivAt (fun v => P.pow (X v) q * P.pow (U v) p * (P.pow (Z v) r)⁻¹) 0 t :=
  (((hX.pow L dX).mul (hU.pow L dU)).mul (hZ.pow L dZ).inv).deriv_zero (by linear_combination h)

/-- `U^p/(X^q Z^r)` is locally constant. -/
theorem Laws.deriv_ratio_mul (L : Laws I P) {X U Z : 𝕜 → 𝕜} {a b c p q r t : 𝕜} (hX : SlopeAt X a t) (hU : SlopeAt U b t)
    (hZ : SlopeAt Z c t) (dX : P.powDefined (X t) q) (dU : P.powDefined (U t) p) (dZ : P.powDefined (Z t) r)
    (h : p * b = q * a + r * c) :
    HasDerivAt (fun v => P.pow (U v) p * (P.pow (X v) q * P.pow (Z v) r)⁻¹) 0 t :=
  ((hU.pow L dU).mul ((hX.pow L dX).mul (hZ.pow L dZ)).inv).deriv_zero (by linear_combination h)

/-! The bases of these rules and their derivatives. -/

theorem hasDerivAt_linear_over (c d t : 𝕜) : HasDerivAt (fun v => 1 + c * v * d⁻¹) (c * d⁻¹) t := by
  simpa using (((hasDerivAt_id' t).const_mul c).mul_const d⁻¹).const_add 1

theorem hasDerivAt_inverse_over (c d : 𝕜) {t : 𝕜} (h : t ≠ 0) :
    HasDerivAt (fun v => 1 + c * (d * v)⁻¹) (-(c * d⁻¹ * (t ^ 2)⁻¹)) t := by
  have := ((hasDerivAt_inv h).const_mul (c * d⁻¹)).const_add 1
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [mul_inv]
  ring

theorem hasDerivAt_inverse_square (c d : 𝕜) {t : 𝕜} (h : t ≠ 0) :
    HasDerivAt (fun v => c + d * (v ^ 2)⁻¹) (-(2 * d * (t ^ 3)⁻¹)) t := by
  refine ((((hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 h)).const_mul d).const_add c).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

/-- `|f|` has the logarithmic derivative of `f`. -/
theorem SlopeAt.abs (E : Ext ℝ) {f : ℝ → ℝ} {l t : ℝ} (h : SlopeAt f l t) :
    SlopeAt (fun v => (Interp.real.withExt E).fn .abs (f v)) l t := by
  refine ⟨abs_ne_zero.2 h.1, ((hasDerivAt_abs h.1).comp t h.2).congr_deriv ?_⟩
  change _ = |f t| * l
  rw [← mul_assoc, sign_mul_self]

/-- A rule with one integral in its result, off its cuts.  The functions of the integrand keep their domains, so the cut of an
`arctan` or a logarithm in the integrand need not be left out. -/
theorem holdsFX_cut_near_rec {hs : List HeadSem} {r : CRule} {n : String} {H e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = []) (hi : r.integrals = [(n, H)])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) r.body ∧
        ∀ e ∈ r.offCutComplex, val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e ∈
          Complex.slitPlane) →
      ∃ (A φ : ℂ → ℂ) (A' : ℂ),
        (∀ v z : ℂ, val (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update (fun k => if k = n then z else env k) "x" v) r.result = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) H ∧
        (∀ z : ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update (fun k => if k = n then z else env k) "x" t) r.result) ∧
        A' + φ t * val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) H =
          val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" t) r.body) :
    r.HoldsFX hs .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  have L := Laws.complexWith E
  have key : AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x" r.conditions
      (cutAway r.body (e :: es)) r.result r.integrals := by
    rw [hi]
    refine L.rec_one fun env hc t hF => ?_
    have hF' := hF.mono fun v hv => (definedF_cutAway_complex r.body (e :: es)).1 ((L.read _ _).2.2 hv)
    obtain ⟨A, φ, A', g1, g2, g3, g4, g5, g6⟩ := h E hE env hc t (hF'.mono fun v hv =>
      ⟨(L.read _ _).2.1 hv.1, fun e he => (L.read _ _).1 ▸ (hv.2 e (h3 ▸ he)).2⟩)
    refine ⟨A, φ, A', g1, g2, g3, g4, g5, g6.trans ?_⟩
    rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_cutAway]
  have ht := hthin E
  rw [h3] at ht ⊢
  refine ⟨by rw [h2]; exact ht, ?_⟩
  simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h4]
  exact key

/-! The last step: the factor cancels the powers that the new integral has. -/

section Cancel
variable {F : Type} [Field F] {x y z : F}

theorem mul_ratio_cancel (hx : x ≠ 0) (hz : z ≠ 0) {u e : F} : 0 + x * y * z⁻¹ * (u * x⁻¹ * z * e) = u * y * e := by
  field_simp; ring

theorem ratio_mul_cancel (hx : x ≠ 0) (hz : z ≠ 0) {u e : F} : 0 + y * (x * z)⁻¹ * (u * x * z * e) = u * y * e := by
  field_simp; ring

theorem ratio_cancel (hz : z ≠ 0) {u e : F} : 0 + y * z⁻¹ * (u * z * e) = u * y * e := by field_simp; ring

theorem ratio_cancel₁ (hz : z ≠ 0) {e : F} : 0 + y * z⁻¹ * (z * e) = y * e := by field_simp; ring

end Cancel

end OSR.Toolkit
