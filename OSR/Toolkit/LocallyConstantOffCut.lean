module

public import OSR.Toolkit.LocallyConstantScale
public import OSR.Toolkit.BranchCutShapes

@[expose] public section

/-!
# Locally constant factors off a branch cut

`holdsFX_split` proves a rule over ℂ in which `u ^ m` becomes `v ^ m` for a base `u = c v`, and the
branch cut of `v` is left out (`CRule.offCutComplex`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Sums, products, and powers with constant exponents of `x` and constants: they are continuous
where they are defined. -/
def Algebraic : Expr → Bool
  | .var _ => true
  | .int _ => true
  | .app2 .add a b => Algebraic a && Algebraic b
  | .app2 .mul a b => Algebraic a && Algebraic b
  | .pow a (.int _) => Algebraic a
  | .pow a e => Algebraic a && holeFree ["x"] e && !e.closed
  | _ => false

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem Laws.continuousAt (L : Laws I P) (env : String → 𝕜) (x : 𝕜) (e : Expr)
    (h : Algebraic e = true) (hd : Dom I P (Function.update env "x" x) e) :
    ContinuousAt (fun y => val I P (Function.update env "x" y) e) x := by
  induction e using Algebraic.induct with
  | case1 n =>
    by_cases hn : n = "x"
    · subst hn
      simp only [val, Function.update_self]
      exact continuousAt_id
    · simpa [val, hn] using continuousAt_const
  | case2 z => simpa [val] using continuousAt_const
  | case3 a b iha ihb =>
    simp only [Algebraic, Bool.and_eq_true] at h
    exact (iha h.1 hd.1).add (ihb h.2 hd.2)
  | case4 a b iha ihb =>
    simp only [Algebraic, Bool.and_eq_true] at h
    exact (iha h.1 hd.1).mul (ihb h.2 hd.2)
  | case5 a z iha =>
    exact (iha h hd.1).zpow₀ z (by by_cases h0 : z < 0; exacts [.inl (hd.2 h0), .inr (by omega)])
  | case6 a e h0 iha =>
    simp only [Algebraic, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hp := fun y => dom_pow_of_open (I := I) (P := P) (ρ := Function.update env "x" y) (a := a) h3
    obtain ⟨d1, d2, d3⟩ := (hp x).1.1 hd
    simp only [(hp _).2, (L.freeOf _ h2).1] at d3 ⊢
    exact ContinuousAt.comp (f := fun y => val I P (Function.update env "x" y) a)
      (L.pow.deriv _ _ d3).continuousAt (iha h1 d1)
  | case7 e => simp [Algebraic] at h
end

section
variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem SplitLaws.continuousIn (S : SplitLaws P) (L : Laws I P) {v : Expr}
    (h : Algebraic v = true) : ContinuousIn S v :=
  fun _ env x hd => L.continuousAt env x v h hd.self_of_nhds

theorem offCut_monomial (Mo : MonomialLaws I P) (L : Laws I P)
    (hl : ∀ c m : 𝕜, I.lnDefined c → P.powDefined c m) (F v : Expr) :
    OffCut P (.ofMonomial Mo L hl) F F v := fun _ h => ⟨h, rfl, trivial⟩
end

theorem offCut_complex (E : Ext ℂ) (F v : Expr) :
    OffCut _ (SplitLaws.complex E) F (cutAway F [v]) v := fun ρ h => by
  have L := Laws.complexWith E
  obtain ⟨h1, h2⟩ := (definedF_cutAway_complex F [v]).1 ((L.read _ _).2.2 h)
  refine ⟨(L.read _ _).2.1 h1, ?_, ?_⟩
  · rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_cutAway]
  · rw [← (L.read _ _).1]
    exact (h2 v (by simp)).2

theorem Laws.conds_of {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {env : String → 𝕜} : ∀ {cs : List Cond}, (∀ c ∈ cs, CondF I P env c) → Conds I P env cs
  | [], _ => trivial
  | c :: _, h => ⟨(L.cond env c).1 (h c (by simp)), L.conds_of fun d hd => h d (by simp [hd])⟩

/-- **A rule with the branch cut of `v` left out**, for a base `u = c v` of its integrand. -/
theorem holdsFX_split {hs : List HeadSem} {r : CRule} (u u' v v' c m : Expr)
    (hr : (decide (r.shape = .antiderivRec) && r.excluded.isEmpty && decide (r.x = "x") &&
      decide (r.offCutComplex = [v]) && Moves r.conditions "x" u && Within u r.body &&
      constCheck r.conditions c m) = true)
    (hsup : Supported HeadSem.complex hs)
    (hsp : ∀ E : Ext ℂ, Splits (Interp.complex.withExt E) (PowerExt.complexWith E)
      r.conditions u u' v v' c)
    (h : ∀ E : Ext ℂ, AntiderivRecHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions (cutAway r.body [v]) r.result r.integrals) : CRule.HoldsFX hs r .complex := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hr
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h8⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h4]
  refine ⟨?_, ?_⟩
  · rw [h3]
    refine cutThin_of_varies fun env hcs t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have L := Laws.complexWith E
    have hcs' := L.conds_of hcs
    have hu := hF.mono fun _ hd => (definedF_within r.body h6).1 hd
    obtain ⟨c1, c0, -⟩ := constCheck.spec h8 L hcs'
    have hv := hu.mono fun y hy => hsp E env hcs' c1 c0 y ((L.read _ _).2.1 hy)
    refine ⟨hv.mono fun y hy => (L.read _ _).2.2 hy.1.2.1, ?_⟩
    obtain ⟨f', hf⟩ := (moves_sound hcs u h5 hu).2
    refine ⟨fun y => (val (Interp.complex.withExt E) (PowerExt.complexWith E) env c)⁻¹ * f' y, ?_⟩
    filter_upwards [hf, nhdsWithin_le_nhds (eventually_eventually_nhds.2 hv)] with y hy he
    refine ⟨(hy.1.const_mul _).congr_of_eventuallyEq (he.mono fun z hz => ?_),
      mul_ne_zero (inv_ne_zero c0) hy.2⟩
    simp only [(L.read _ _).1, hz.2.2.2]
    field_simp
  · simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h3]
    exact h E

theorem lnDefined_realWith (E : Ext ℝ) (c m : ℝ) (h : (Interp.real.withExt E).lnDefined c) :
    (PowerExt.realWith E).powDefined c m := .inl h

theorem lnDefined_real (c m : ℝ) (h : Interp.real.lnDefined c) : PowerExt.real.powDefined c m :=
  .inl h

/-- `u = e x` and `v = x`. -/
theorem splits_mul_var {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} {cs : List Cond}
    {e : String} (h : e ≠ "x") : Splits I P cs (.app2 .mul (.var e) (.var "x"))
      (.app2 .mul (.var e) (.var "x")) (.var "x") (.var "x") (.var e) := fun env _ _ _ y _ => by
  simp [Dom, val, h]

/-- `u = c v`, and other forms of `u` and `v`: by the field operations. -/
macro "split_bases" L:ident : tactic => `(tactic| (
  have := ($L).fn
  first
    | grind
    | (repeat' apply And.intro) <;> first | trivial | assumption | grind))

end OSR.Toolkit
