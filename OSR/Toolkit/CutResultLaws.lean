module

public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.ReductionTwoIntegrals
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rules whose result has a logarithm that the integrand does not have

Over ℂ the points on the cut of that logarithm are left out, and the proof may use that every listed
expression is off its cut (`holdsFX_offCut_near`, `holdsFX_offCut_near_rec`).  Over ℝ the logarithm is
`ln|v|`.  `LogOn` is what a proof for both needs. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `g` is a logarithm at the values that satisfy `S`. -/
structure LogOn (g : 𝕜 → 𝕜) (S : 𝕜 → Prop) : Prop where
  ne : ∀ u, S u → u ≠ 0
  deriv : ∀ u, S u → HasDerivAt g u⁻¹ u

/-- `ln|v|` over ℝ. -/
theorem LogOn.abs (E : Ext ℝ) :
    LogOn (fun v => (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs v)) (· ≠ 0) where
  ne _ h := h
  deriv u h := by
    simp only [ln_abs_real]
    exact Real.hasDerivAt_log h

/-- `ln(v)` over ℂ, off its cut. -/
theorem LogOn.offLog (E : Ext ℂ) : LogOn (offLog E).ln (· ∈ Complex.slitPlane) where
  ne _ h := Complex.slitPlane_ne_zero h
  deriv _ h := Complex.hasDerivAt_log h

/-- The derivative of `g(Y)`. -/
theorem LogOn.comp {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S) {Y : 𝕜 → 𝕜} {Y' t : 𝕜} (hY : HasDerivAt Y Y' t)
    (h : S (Y t)) : HasDerivAt (fun v => g (Y v)) ((Y t)⁻¹ * Y') t :=
  (G.deriv _ h).comp t hY

/-- One more cut `e`, from the derivative of `e` off the other cuts. -/
theorem cutThin_cons_of_deriv {E : Ext ℂ} {x : String} {cs : List Cond} {F e : Expr} {es : List Expr}
    (h1 : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F es)
    (h : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) F ∧
        ∀ e ∈ es, val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) e ∈
          Complex.slitPlane) →
      ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) e ∧
        HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env x v) e)
          (f' v) v ∧ f' v ≠ 0) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F (e :: es) :=
  cutThin_cons h1 (cutThin_of_varies fun env hc t hF e' he => by
    obtain rfl := List.mem_singleton.1 he
    have L := Laws.complexWith E
    obtain ⟨f', hf⟩ := h env (L.conds hc) t (hF.mono fun v hv => by
      obtain ⟨h1, h2⟩ := (definedF_cutAway_complex _ _).1 hv
      exact ⟨(L.read _ _).2.1 h1, fun e he => (L.read _ _).1 ▸ (h2 e he).2⟩)
    refine ⟨hf.mono fun v hv => (L.read _ _).2.2 hv.1, f', nhdsWithin_le_nhds (hf.mono fun v hv => ⟨?_, hv.2.2⟩)⟩
    simpa only [(L.read _ _).1] using hv.2.1)

/-- Nothing left out. -/
theorem cutThin_nil {E : Ext ℂ} {x : String} {cs : List Cond} {F : Expr} :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F [] :=
  fun _ _ _ hF => hF.eventually_nhds.frequently

/-- A rule with one integral in its result, from the derivative of the result near one point. -/
theorem Laws.rec_one_at {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {x n : String} {F G H : Expr}
    {env : String → 𝕜} {t : 𝕜}
    (h : ∀ᶠ t in 𝓝 t, ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
        (∀ v z : 𝕜, val I P (Function.update (fun k => if k = n then z else env k) x v) G = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        Dom I P (Function.update env x t) H ∧
        (∀ z : 𝕜, Dom I P (Function.update (fun k => if k = n then z else env k) x t) G) ∧
        A' + φ t * val I P (Function.update env x t) H = val I P (Function.update env x t) F) :
    (∀ i ∈ [(n, H)], ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ [(n, H)], HasDerivAt (Φ i.1) (evalF I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedF I P (recEnv env ([(n, H)].map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalF I P (recEnv env ([(n, H)].map (·.1)) Φ x v) G)
              (evalF I P (Function.update env x t) F) t := by
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, recEnv env [n] Φ x v =
      Function.update (fun k => if k = n then Φ n v else env k) x v := by
    intro Φ v
    unfold recEnv
    congr 1
    funext k
    by_cases k1 : k = n
    · simp [k1]
    · simp [k1]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h.mono fun v hv => ?_, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact h.mono fun v ⟨_, _, _, _, _, _, h1, _⟩ => (L.read _ _).2.2 h1
  · obtain ⟨_, _, _, _, _, _, _, hG, _⟩ := hv
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).2.2 (hG _)
  · obtain ⟨A, φ, A', e, hA, hφ, -, -, hv⟩ := h.self_of_nhds
    have k1 := hΦ (n, H) (by simp)
    rw [(L.read _ H).1] at k1
    rw [(L.read _ F).1, ← hv]
    refine ((hA.fun_add (hφ.fun_mul k1)).congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.read _ _).1.trans (e v _)

variable {hs : List HeadSem} {r : CRule}

/-- A rule without an integral in its result, off the cuts of the result. -/
theorem holdsFX_offCut_near (hr : (decide (r.shape = .antideriv) && offCutReady r) = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (offLog E) (offLogPower E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (offLog E) (offLogPower E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex, val (offLog E) (offLogPower E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      ∃ (A : ℂ → ℂ) (A' : ℂ), HasDerivAt A A' t ∧
        val (offLog E) (offLogPower E) (Function.update env r.x t) r.body = A' ∧
        ∀ᶠ v in 𝓝 t, Dom (offLog E) (offLogPower E) (Function.update env r.x v) r.result ∧
          val (offLog E) (offLogPower E) (Function.update env r.x v) r.result = A v) :
    r.HoldsFX hs .complex :=
  holdsFX_offCut_result hr hsup hthin fun E hE env hc t hF hcut => by
    have L := Laws.offLog E
    obtain ⟨A, A', hA, e, hG⟩ := h E hE env (L.conds hc) t (by
      filter_upwards [hF, hcut] with v h1 h2
      exact ⟨(L.read _ _).2.1 h1, fun e he => (L.read _ _).1 ▸ h2 e he⟩)
    exact L.antideriv_at hA e hG

/-- A rule with one integral in its result, off the cuts of the result. -/
theorem holdsFX_offCut_near_rec {n : String} {H : Expr}
    (hr : (decide (r.shape = .antiderivRec) && offCutReady r) = true) (hi : r.integrals = [(n, H)])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → ∀ env : String → ℂ,
      Conds (offLog E) (offLogPower E) env r.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (offLog E) (offLogPower E) (Function.update env r.x v) r.body ∧
        ∀ e ∈ r.offCutComplex, val (offLog E) (offLogPower E) (Function.update env r.x v) e ∈ Complex.slitPlane) →
      ∃ (A φ : ℂ → ℂ) (A' : ℂ),
        (∀ v z : ℂ, val (offLog E) (offLogPower E)
          (Function.update (fun k => if k = n then z else env k) r.x v) r.result = A v + φ v * z) ∧
        HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
        Dom (offLog E) (offLogPower E) (Function.update env r.x t) H ∧
        (∀ z : ℂ, Dom (offLog E) (offLogPower E)
          (Function.update (fun k => if k = n then z else env k) r.x t) r.result) ∧
        A' + φ t * val (offLog E) (offLogPower E) (Function.update env r.x t) H =
          val (offLog E) (offLogPower E) (Function.update env r.x t) r.body) :
    r.HoldsFX hs .complex :=
  holdsFX_offCut_result_rec hr hsup hthin fun E hE env hc t hF hcut => by
    have L := Laws.offLog E
    rw [hi]
    refine L.rec_one_at ?_
    filter_upwards [hF.eventually_nhds, hcut.eventually_nhds] with s h1 h2
    refine h E hE env (L.conds hc) s ?_
    filter_upwards [h1, h2] with v h3 h4
    exact ⟨(L.read _ _).2.1 h3, fun e he => (L.read _ _).1 ▸ h4 e he⟩

end OSR.Toolkit
