module

public import OSR.Toolkit.BranchCutPoints

@[expose] public section

/-!
# Rules whose proof uses that the listed expressions are off their cuts

`holdsFX_offCut` and `holdsFX_offCut_away` give the proof in `offLog` only that the integrand `F` is
defined. Here it is about `cutAway F es`, so it may use that every listed expression is off its cut;
a
result with a power or logarithm that the integrand does not have needs that. The proof can be the
same
as over ℝ, where `cutAway F es` asks for the listed expressions to be positive.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : Ext ℂ} {env : String → ℂ}

/-- `u^(1/2)` is defined in `offLog` where `u` is off the cut. -/
theorem half_offLog (u : ℂ) : (offLogPower E).powDefined u (1 / 2) ↔ u ∈ Complex.slitPlane :=
  or_iff_left fun h => h.2.elim one_half_ne_int

/-- `u^w = exp(w ln u)` in `offLog`. -/
theorem ln_mul_offLog (E : Ext ℂ) (u w : ℂ) (h : (offLog E).lnDefined u) :
    (offLogPower E).powDefined u w ∧ (offLogPower E).pow u w = (offLog E).exp
        ((offLog E).ln u * w) :=
  ⟨.inl h, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) w⟩

section Cut

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Off : 𝕜 → Prop} {x : String} {F : Expr} {es : List Expr}

/-- Where `cutAway F es` is defined near `t`, `F` is, and every listed expression is off its cut. -/
theorem eventually_cutAway (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) {env : String → 𝕜} {t : 𝕜}
    (h : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) (cutAway F es)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) F) ∧
      ∀ᶠ v in 𝓝 t, ∀ e ∈ es, Off (evalF I P (Function.update env x v) e) :=
  ⟨h.mono fun _ hv => ((definedF_cutAway hP F es).1 hv).1,
    h.mono fun _ hv e he => (((definedF_cutAway hP F es).1 hv).2 e he).2⟩

end Cut

/-- Taking the cuts away twice is the same as once. -/
theorem definedF_cutAway_twice (F : Expr) (es : List Expr) :
    DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (cutAway (cutAway F es) es) ↔
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (cutAway F es) := by
  rw [definedF_cutAway_complex (cutAway F es), definedF_cutAway_complex F]
  exact and_iff_left_of_imp And.right

/-- A statement about an integrand depends only on its values and on where it is defined. -/
theorem holdsShapeOfF_congr {r r' : CRule} {F F' : Expr}
    (hr : r'.shape = r.shape ∧ r'.x = r.x ∧ r'.conditions = r.conditions ∧ r'.result = r.result ∧
      r'.integrals = r.integrals)
    (hs : r.shape = .antideriv ∨ r.shape = .antiderivRec ∨ r.shape = .antiderivShared)
    (hd : ∀ env, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F ↔
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F')
    (hv : ∀ env, evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env F =
      evalF (Interp.complex.withExt E) (PowerExt.complexWith E) env F')
    (h : r'.HoldsShapeOfF (Interp.complex.withExt E) (PowerExt.complexWith E) F') :
    r.HoldsShapeOfF (Interp.complex.withExt E) (PowerExt.complexWith E) F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  rcases hs with hs | hs | hs <;> simp only [CRule.HoldsShapeOfF, h1, h2, h3, h4, h5, hs] at h ⊢
  · simpa only [AntiderivHoldsUnderF, hd, hv] using h
  · simpa only [AntiderivRecHoldsF, hd, hv] using h
  · simpa only [AntiderivSharedHoldsF, hd, hv] using h

theorem definedF_away_congr {F F' : Expr} (ps : List Expr)
    (hd : DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F ↔
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env F') :
    DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (away F ps) ↔
      DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) env (away F' ps) := by
  rw [definedF_away, definedF_away, hd]

/-- **A rule off its branch cuts over ℂ**, from a proof in `offLog` for the integrand without the
cuts. -/
theorem holdsFX_offCut_body {hs : List HeadSem} {r : CRule}
    (hr : (offCutReady (r.offCut r.offCutComplex) || offCutAwayReady
        (r.offCut r.offCutComplex)) = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs →
      (r.offCut r.offCutComplex).HoldsShapeF (offLog E) (offLogPower E)) : r.HoldsFX hs .complex :=
          by
  have hthin' : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions (cutAway r.body r.offCutComplex) r.offCutComplex :=
    fun E hE env hc t ht => Eventually.frequently (by
      simp only [definedF_cutAway_twice]
      exact eventually_eventually_nhds.2 ht)
  have key : (r.offCut r.offCutComplex).HoldsFX hs .complex :=
    (Bool.or_eq_true_iff.1 hr).elim (fun hr => holdsFX_offCut hr hsup hthin' h)
      fun hr => holdsFX_offCut_away hr hsup hthin' h
  have hshape : r.shape = .antideriv ∨ r.shape = .antiderivRec ∨ r.shape = .antiderivShared := by
    simp only [offCutReady, offCutAwayReady, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      CRule.offCut] at hr
    rcases hr with hr | hr
    · exact (of_decide_eq_true hr.1.1.1.1.1.1.1).elim .inl fun h => .inr (.inl h)
    · exact (of_decide_eq_true hr.1.1.1.1.1.1.1.1.1).elim (fun h => .inr (.inl h)) fun h => .inr
        (.inr h)
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := key.2 E hE
  simp only [CRule.offCut] at h2
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · rw [hes] at h2
    exact h2
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  have h3 := h2.2
  simp only [CRule.HoldsShapeF, CRule.offCut] at h3 ⊢
  rcases hps : r.excluded with _ | ⟨p, ps⟩
  · simp only [hps] at h3 ⊢
    exact holdsShapeOfF_congr ⟨rfl, rfl, rfl, rfl, rfl⟩ hshape
      (fun _ => (definedF_cutAway_twice _ _).symm) (fun _ => (evalF_cutAway _ _).symm) h3
  · simp only [hps] at h3 ⊢
    refine ⟨fun env hc t ht => h3.1 env hc t ?_, ?_⟩
    · simpa only [definedF_cutAway_twice] using ht
    · exact holdsShapeOfF_congr ⟨rfl, rfl, rfl, rfl, rfl⟩ hshape
        (fun _ => definedF_away_congr _ (definedF_cutAway_twice _ _).symm)
        (fun _ => by simp only [evalF_away, evalF_cutAway]) h3.2

end OSR.Toolkit
