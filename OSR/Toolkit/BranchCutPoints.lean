module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ExcludedPoints
public import OSR.Heads.PolyLog

@[expose] public section

/-!
# Rules that leave out a branch cut and isolated points

`holdsFX_offCut` for a rule that also has excluded points (`CRule.excluded`), such as those where a
residual integrand divides by `a + b ln(c x^n)`.  Every logarithm and arctangent in the
excluded expressions has to be listed in `CRule.offCutComplex` too.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : Ext ℂ} {x : String} {cs : List Cond} {F G : Expr} {es ps : List Expr}
  {ints : List (String × Expr)}

/-- The excluded points are isolated off the cuts if they are in `offLog`. -/
theorem excludedIsolatedF_offCut (hF : plainBodies F = true) (hl : Listed es F = true)
    (hp : ∀ p ∈ ps, plainBodies p = true) (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : ExcludedIsolatedF (offLog E) (offLogPower E) x cs F ps) :
    ExcludedIsolatedF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs (cutAway F es)
      ps := by
  intro env hc t ht p hm
  have ht' := ht.mono fun v hv => (definedF_cutAway_complex F es).1 hv
  refine (h env (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedF_offLog_and (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
    p hm).mono fun v hv => ⟨(definedF_of_offLog_and p).1 (hp p hm) hv.1, ?_⟩
  have h2 := hv.2
  rwa [evalF_offLog p] at h2

/-- `antiderivRecHoldsF_offCut` for a rule with excluded points. -/
theorem antiderivRecHoldsF_offCut_away (hF : plainBodies F = true) (hG : plainBodies G = true)
    (hi : ∀ i ∈ ints, plainBodies i.2 = true) (hl : Listed es F = true)
    (hp : ∀ p ∈ ps, plainBodies p = true) (hlp : ∀ p ∈ ps, Listed es p = true)
    (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : AntiderivRecHoldsF (offLog E) (offLogPower E) x cs (away F ps) G ints) :
    AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs
      (away (cutAway F es) ps) G ints := by
  refine antiderivRecHoldsF_away.2 fun env hc t ht => ?_
  obtain ⟨h1, h2⟩ := antiderivRecHoldsF_away.1 h env
    (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t (ht.mono fun v hv => by
      have h3 := (definedF_cutAway_complex F es).1 hv.1
      have h4 := fun e he => (h3.2 e he).2
      refine ⟨(definedF_offLog_and h4 F).1 hF hl h3.1, fun p hm =>
        ⟨(definedF_offLog_and h4 p).1 (hp p hm) (hlp p hm) (hv.2 p hm).1, ?_⟩⟩
      rw [evalF_offLog p]
      exact (hv.2 p hm).2)
  refine ⟨fun i him => (h1 i him).mono fun v => (definedF_of_offLog_and i.2).1 (hi i him),
    fun Φ hΦ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 Φ fun i him => by
    rw [evalF_offLog i.2]; exact hΦ i him
  refine ⟨h3.mono fun v => (definedF_of_offLog_and G).1 hG, ?_⟩
  simp only [evalF_offLog] at h4
  simpa only [evalF_cutAway] using h4

/-- The same for a rule whose residual integrals share a constant. -/
theorem antiderivSharedHoldsF_offCut_away (hF : plainBodies F = true) (hG : plainBodies G = true)
    (hi : ∀ i ∈ ints, plainBodies i.2 = true) (hl : Listed es F = true)
    (hp : ∀ p ∈ ps, plainBodies p = true) (hlp : ∀ p ∈ ps, Listed es p = true)
    (hcs : ∀ c ∈ cs, plainCond c = true)
    (h : AntiderivSharedHoldsF (offLog E) (offLogPower E) x cs (away F ps) G ints) :
    AntiderivSharedHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) x cs
      (away (cutAway F es) ps) G ints := by
  refine antiderivSharedHoldsF_away.2 fun env hc t ht Φ hΦ => ?_
  obtain ⟨h1, h3, h4⟩ := antiderivSharedHoldsF_away.1 h env
    (fun c hm => condF_offLog (hcs c hm) (hc c hm)) t (ht.mono fun v hv => by
      have h3 := (definedF_cutAway_complex F es).1 hv.1
      have h4 := fun e he => (h3.2 e he).2
      refine ⟨(definedF_offLog_and h4 F).1 hF hl h3.1, fun p hm =>
        ⟨(definedF_offLog_and h4 p).1 (hp p hm) (hlp p hm) (hv.2 p hm).1, ?_⟩⟩
      rw [evalF_offLog p]
      exact (hv.2 p hm).2) Φ fun i him => by rw [evalF_offLog i.2]; exact hΦ i him
  refine ⟨fun i him => (h1 i him).mono fun v => (definedF_of_offLog_and i.2).1 (hi i him),
    h3.mono fun v => (definedF_of_offLog_and G).1 hG, ?_⟩
  simp only [evalF_offLog] at h4
  simpa only [evalF_cutAway] using h4

/-- What `holdsFX_offCut_away` asks of a rule besides its proof; `by decide` shows it. -/
def offCutAwayReady (r : CRule) : Bool :=
  decide (r.shape = .antiderivRec ∨ r.shape = .antiderivShared) && !r.excluded.isEmpty &&
    !r.offCutComplex.isEmpty && plainBodies r.body && plainBodies r.result &&
    r.integrals.all (plainBodies ·.2) && Listed r.offCutComplex r.body &&
    r.excluded.all plainBodies && r.excluded.all (Listed r.offCutComplex) && r.conditions.all plainCond

/-- **A rule off its branch cuts and its excluded points over ℂ**, from a proof in `offLog`. -/
theorem holdsFX_offCut_away {hs : List HeadSem} {r : CRule} (hr : offCutAwayReady r = true)
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs → CutThin (Interp.complex.withExt E)
      (PowerExt.complexWith E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : Ext ℂ, E.Admits HeadSem.complex hs →
      r.HoldsShapeF (offLog E) (offLogPower E)) : r.HoldsFX hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [offCutAwayReady, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hp⟩, hlp⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  rcases hps : r.excluded with _ | ⟨p, ps⟩
  · simp [hps] at hex
  rw [hes] at h1 hl hlp
  rw [hps] at hp hlp
  refine ⟨h1, ?_⟩
  rcases hs with hs | hs <;>
    simp only [CRule.HoldsShapeF, CRule.offCut, hps, CRule.HoldsShapeOfF, hs] at h2 ⊢
  · exact ⟨excludedIsolatedF_offCut hF hl hp hcs h2.1,
      antiderivRecHoldsF_offCut_away hF hG hi hl hp hlp hcs h2.2⟩
  · exact ⟨excludedIsolatedF_offCut hF hl hp hcs h2.1,
      antiderivSharedHoldsF_offCut_away hF hG hi hl hp hlp hcs h2.2⟩

/-- Where `PolyLog[2, z]` is off its cut, `ln(1 - z)` is. -/
theorem one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ Heads.polyLogPlane) : 1 - z ∈ Complex.slitPlane := by
  rcases hz with h | h
  · exact Complex.mem_slitPlane_iff.2 (.inr (by simpa using h))
  · exact Complex.mem_slitPlane_iff.2 (.inl (by simpa using h))

/-- `f (d + e x)^n` varies, for a cut in the argument of its logarithm. -/
theorem cutThin_mul_linear_pow {f d e n : String} (hfx : f ≠ x) (hdx : d ≠ x) (hex : e ≠ x)
    (hnx : n ≠ x) (hf : .ne (.var f) (.int 0) ∈ cs) (he : .ne (.var e) (.int 0) ∈ cs)
    (hn : .ne (.var n) (.int 0) ∈ cs)
    (hw : Within (.app2 .mul (.var f) (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var x)))
      (.var n))) F = true)
    (hw' : Within (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var x))) (.var n)) F = true) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) x cs F
      [.app2 .mul (.var f) (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var x))) (.var n))] :=
  cutThin_within (by simpa using hw) fun env hcs t hF a ha => by
    obtain rfl := List.mem_singleton.1 ha
    have h1 := hcs _ hf
    have h2 := hcs _ he
    have h3 := hcs _ hn
    simp only [CondF, DefinedF, evalF, Int.cast_zero, true_and] at h1 h2 h3
    have h4 := powDefined_of_definedF _ hnx (hF _ hw')
    simp only [evalF, Function.update_self, Function.update_of_ne hdx, Function.update_of_ne hex] at h4
    refine ((((Varies.var t).const_mul h2).const_add (env d)).pow h3 h4 |>.const_mul h1).congr
      fun v => ?_
    simp [evalF, PowerExt.complexWith, Function.update_of_ne hdx, Function.update_of_ne hex,
      Function.update_of_ne hfx, Function.update_of_ne hnx]

end OSR.Toolkit
