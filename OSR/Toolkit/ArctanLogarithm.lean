module

public import OSR.Toolkit.BranchCutDirect
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section

/-!
# The arctangent as two logarithms, over ℂ

`arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)` for all `w` except on the lower half of the cut of the arctangent
(`w = -i y` with `y ≥ 1`), where the principal value taken there has the other sign.  So a rule that splits an arctangent in this
way needs only the cut `1 - i w`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem arctan_eq_logs {w : ℂ} (h1 : 1 + Complex.I * w ≠ 0) (h2 : 1 - Complex.I * w ∈ Complex.slitPlane) :
    Complex.arctan w = Complex.I * 2⁻¹ * Complex.log (1 - Complex.I * w) - Complex.I * 2⁻¹ * Complex.log (1 + Complex.I * w) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + Complex.I * w := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 - Complex.I * w := ⟨_, rfl⟩
  have huv : u + v = 2 := by rw [hu, hv]; ring
  rw [← hu] at h1 ⊢
  rw [← hv] at h2 ⊢
  have v0 := Complex.slitPlane_ne_zero h2
  have ha : -Real.pi < Complex.arg u - Complex.arg v ∧ Complex.arg u - Complex.arg v ≤ Real.pi := by
    have hi : v.im = -u.im := by have := congrArg Complex.im huv; simp at this; linarith
    rcases lt_trichotomy u.im 0 with h0 | h0 | h0
    · obtain ⟨-, -, -, h3, h4⟩ := arg_conjugate (u := v) (v := u) (by rw [add_comm, huv]) (by linarith)
      constructor <;> linarith [Real.pi_pos, (arg_conjugate (u := v) (v := u) (by rw [add_comm, huv]) (by linarith)).1]
    · have h3 : 0 < v.re := h2.resolve_right fun h => h (by rw [hi, h0, neg_zero])
      rw [Complex.arg_eq_zero_iff.2 ⟨h3.le, by rw [hi, h0, neg_zero]⟩, sub_zero]
      exact ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
    · obtain ⟨h3, -, -, h4, h5⟩ := arg_conjugate huv h0
      constructor <;> linarith [Real.pi_pos]
  have him : (Complex.log u - Complex.log v).im = Complex.arg u - Complex.arg v := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
  rw [Complex.arctan, show (1 + w * Complex.I) / (1 - w * Complex.I) = Complex.exp (Complex.log u - Complex.log v) by
    rw [Complex.exp_sub, Complex.exp_log h1, Complex.exp_log v0, hu, hv, mul_comm w], Complex.log_exp (him ▸ ha.1) (him ▸ ha.2)]
  ring

/-- `(i/2) n₁ - (i/2) n₂`. -/
abbrev halfDifference (n₁ n₂ : String) : Expr :=
  .app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var n₁))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var n₂))

/-- A rule over ℂ that writes the integrand as `(i/2) H₁ - (i/2) H₂`, where this holds off the listed cuts. -/
theorem holdsFX_halfDifference {hs : List HeadSem} {r : CRule} {n₁ n₂ : String} {H₁ H₂ : Expr}
    (hr : r.shape = .antiderivRec ∧ r.excluded = [] ∧ r.offCutComplex ≠ []) (hn : n₁ ≠ n₂ ∧ n₁ ≠ r.x ∧ n₂ ≠ r.x)
    (hG : r.result = halfDifference n₁ n₂) (hH : r.integrals = [(n₁, H₁), (n₂, H₂)])
    (hsup : Supported HeadSem.complex hs) (hi : Heads.imaginaryUnit ∈ hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.head ⟨"nums1", "i"⟩ [] = Complex.I → E.headDefined ⟨"nums1", "i"⟩ [] → ∀ env : String → ℂ,
      Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env r.body →
      (∀ e ∈ r.offCutComplex, val (Interp.complex.withExt E) (PowerExt.complexWith E) env e ∈ Complex.slitPlane) →
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env H₁ ∧
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env H₂ ∧
        val (Interp.complex.withExt E) (PowerExt.complexWith E) env r.body =
          Complex.I * 2⁻¹ * val (Interp.complex.withExt E) (PowerExt.complexWith E) env H₁ -
            Complex.I * 2⁻¹ * val (Interp.complex.withExt E) (PowerExt.complexWith E) env H₂) :
    r.HoldsFX hs .complex := by
  refine holdsFX_offCut_rec hr hsup hthin fun E hE => ?_
  obtain ⟨hi1, hi2⟩ := imaginaryUnit_complex hi hE
  have L := Laws.complexWith E
  replace hi1 : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi1
  replace hi2 : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi2
  have a1 : ∀ env, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env (.head ⟨"nums1", "i"⟩ (.args [])) = Complex.I :=
    fun env => by read_rule; exact hi1
  have a2 : ∀ env, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (.head ⟨"nums1", "i"⟩ (.args [])) :=
    fun env => by read_rule; exact hi2
  have key : AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) r.x r.conditions
      (cutAway r.body r.offCutComplex) (halfDifference n₁ n₂) [(n₁, H₁), (n₂, H₂)] := by
    refine L.rec_two hn.1 fun env _ t hF => ?_
    have h1 := (definedF_cutAway_complex r.body r.offCutComplex).1 ((L.read _ _).2.2 hF.self_of_nhds)
    obtain ⟨d1, d2, e⟩ := h E hi1 hi2 _ ((L.read _ _).2.1 h1.1) fun e he => (L.read _ e).1 ▸ (h1.2 e he).2
    refine ⟨fun _ => 0, fun _ => Complex.I * 2⁻¹, fun _ => -(Complex.I * 2⁻¹), 0, fun v z₁ z₂ => ?_, hasDerivAt_const _ _,
      hasDerivAt_const _ _, hasDerivAt_const _ _, d1, d2, fun z₁ z₂ => ?_, ?_⟩
    · simp only [val, a1, Function.update_of_ne hn.2.1, Function.update_of_ne hn.2.2, ite_eq_right hn.1.symm, ite_true]
      push_cast
      ring
    · simp [Dom, val, a2]
    · have h2 : val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env r.x t)
          (cutAway r.body r.offCutComplex) = val (Interp.complex.withExt E) (PowerExt.complexWith E)
            (Function.update env r.x t) r.body := by
        rw [← (L.read _ _).1, evalF_cutAway, (L.read _ _).1]
      rw [h2, e]
      ring
  intro env hc t hF
  have := key env hc t (hF.mono fun v hv => (definedF_cutAway_complex r.body r.offCutComplex).2 hv)
  simpa only [hG, hH, evalF_cutAway] using this

/-- A cut is thin where the listed expression has a derivative that is not zero, at every point. -/
theorem cutThin_of_deriv {E : Ext ℂ} {x : String} {cs : List Cond} {F e : Expr}
    (h : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs → ∀ v : ℂ,
      Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) F →
      ∃ f' : ℂ, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) e ∧
        HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) e) f' v ∧ f' ≠ 0) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F [e] :=
  cutThin_cons_of_deriv cutThin_nil fun env hc _ hF => by
    classical
    refine ⟨fun v => if hv : Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) F then
      (h env hc v hv).choose else 0, hF.mono fun v hv => ?_⟩
    simp only [dite_eq_left hv.1]
    exact (h env hc v hv.1).choose_spec

/-- `arctan_eq_logs` in the interpretation, for an arctangent with a value. -/
theorem arctan_split {E : Ext ℂ} {w : ℂ} (hA : (Interp.complex.withExt E).arctanDefined w)
    (h : 1 + -1 * Complex.I * w ∈ Complex.slitPlane) :
    (Interp.complex.withExt E).lnDefined (1 + -1 * Complex.I * w) ∧ (Interp.complex.withExt E).lnDefined (1 + Complex.I * w) ∧
      (Interp.complex.withExt E).arctan w = Complex.I * 2⁻¹ * (Interp.complex.withExt E).ln (1 + -1 * Complex.I * w) -
        Complex.I * 2⁻¹ * (Interp.complex.withExt E).ln (1 + Complex.I * w) := by
  have h1 : 1 + Complex.I * w ≠ 0 := fun h0 => hA.1 (by linear_combination -Complex.I * h0 + w * Complex.I_sq)
  have e : 1 + -1 * Complex.I * w = 1 - Complex.I * w := by ring
  rw [e] at h ⊢
  exact ⟨Complex.slitPlane_ne_zero h, h1, arctan_eq_logs h1 h⟩

end OSR.Toolkit
