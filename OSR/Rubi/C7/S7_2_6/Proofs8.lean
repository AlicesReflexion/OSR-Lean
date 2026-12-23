module

public import OSR.Rubi.C7.S7_2_6.Proofs4
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffCutThin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: rules for `arccosh(u)` over ℝ, inside the domain (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 f(u)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S7_2_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule22` over ℝ, off the end points of the domain of `arccosh`, where the inner function is
differentiable and not constant. -/
def rule22_nonconstant : CRule := {rule22 with
  id := rule22.id ++ "_nonconstant"
  conditions := rule22.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccosh (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))]}

noncomputable def rule22_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule22_nonconstant_reduction {E : Ext ℝ} (L : Laws (Interp.real.withExt E) (PowerExt.realWith E))
    (cc : CoshCalc (Interp.real.withExt E))
    (rd : ReadsDerivative (Interp.real.withExt E)) (dd : ReadsDifferentiable (Interp.real.withExt E)) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule22_nonconstant.conditions
      (cutAway rule22_nonconstant.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))])
        rule22_nonconstant.result rule22_nonconstant.integrals := by
  refine L.reduction_near_cut (derivative% rule22_nonconstant) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : -1 + E.fn "u" [x] ≠ 0 := by
    have := hC.self_of_nhds
    simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using this.2.ne'
  simp only [rule22_nonconstant, rule22, onFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  obtain ⟨hu, hf⟩ := hF
  have hu' := hN.mono fun _ h => h.1
  obtain ⟨k1, k3⟩ := rd.at hu' ((dd _).1 hc.1.2 x (hN.mono fun _ h => ⟨h.1, h⟩))
  have k2 := And.intro k3 hu'
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne hr1 h1) (L.root_ne hr2 hr3)
  refine ⟨⟨k1, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arccosh cc hf h1 rfl⟩, ?_⟩
  ring

theorem rule22_nonconstant_thin {E : Ext ℝ} (dd : ReadsDifferentiable (Interp.real.withExt E))
    (dn : ReadsNonconstant (Interp.real.withExt E)) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule22_nonconstant.conditions
      rule22_nonconstant.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      rule22_nonconstant.body → E.fnDefined "u" [v] := fun v h => by
    simp [rule22_nonconstant, rule22, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rule22_nonconstant, rule22, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht'
  obtain ⟨⟨-, d⟩, -, n⟩ := hc
  obtain ⟨l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (Interp.real.withExt E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_lt (a := 1) D (l2.mono fun _ h => h) N).and_eventually
    (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using h3, ?_⟩
  have h4 := hv.1
  simp [evalF, evalArgsF]
  exact h4

theorem rule22_nonconstant_v2fractional_real : CRule.HoldsFX rule22_nonconstant.heads
    rule22_nonconstant .real :=
  ⟨by simp [Supported, rule22_nonconstant.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := readsDifferentiable_real (by simp [rule22_nonconstant.heads]) hE
    ⟨(rule22_nonconstant_thin dd (readsNonconstant_real (by simp [rule22_nonconstant.heads]) hE)).covers,
      rule22_nonconstant_reduction (.realWith E) (CoshCalc.realWith E)
        (readsDerivative_real (by simp [rule22_nonconstant.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rule22_nonconstant_offCutThin_real : rule22_nonconstant.OffCutThinReal rule22_nonconstant.heads := fun _ hE =>
  rule22_nonconstant_thin (readsDifferentiable_real (by simp [rule22_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule22_nonconstant.heads]) hE)

/-- `rule23` over ℝ, off the end points of the domain of `arccosh`, where the inner function is
differentiable and not constant. -/
def rule23_nonconstant : CRule := {rule23 with
  id := rule23.id ++ "_nonconstant"
  conditions := rule23.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccosh (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))]}

noncomputable def rule23_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule23_nonconstant_reduction {E : Ext ℝ} (L : Laws (Interp.real.withExt E) (PowerExt.realWith E))
    (cc : CoshCalc (Interp.real.withExt E))
    (rd : ReadsDerivative (Interp.real.withExt E)) (dd : ReadsDifferentiable (Interp.real.withExt E)) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule23_nonconstant.conditions
      (cutAway rule23_nonconstant.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))])
        rule23_nonconstant.result rule23_nonconstant.integrals := by
  refine L.reduction_near_cut (derivative% rule23_nonconstant) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : -1 + E.fn "u" [x] ≠ 0 := by
    have := hC.self_of_nhds
    simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using this.2.ne'
  simp only [rule23_nonconstant, rule23, onFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Conds, CondVal,
      CondF, Doms, Dom, val, withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  have hu' := hN'.mono fun _ h => h.1
  obtain ⟨k1, k3⟩ := rd.at hu' ((dd _).1 hc.2.2.2.2.1.2 x (hN'.mono fun _ h => ⟨h.1, h⟩))
  have k2 := And.intro k3 hu'
  obtain ⟨hr1, hr2, hr3⟩ := cc.root _ hf
  have h0 := mul_ne_zero (L.root_ne hr1 h1) (L.root_ne hr2 hr3)
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨⟨hu, hr1⟩, hu, hr2⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2,
      FnDeriv.arccosh cc hf h1 rfl⟩, ?_⟩
  linear_combination ((PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" *
      ((Interp.real.withExt E).fn .arccosh) ((Interp.real.withExt E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule23_nonconstant_thin {E : Ext ℝ} (dd : ReadsDifferentiable (Interp.real.withExt E))
    (dn : ReadsNonconstant (Interp.real.withExt E)) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule23_nonconstant.conditions
      rule23_nonconstant.body [(.app2 .add (.int (-1)) (.fn "u" (.args [.var "x"])))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      rule23_nonconstant.body → E.fnDefined "u" [v] := fun v h => by
    simp [rule23_nonconstant, rule23, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rule23_nonconstant, rule23, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht'
  obtain ⟨-, -, -, -, ⟨-, d⟩, -, n⟩ := hc
  obtain ⟨-, l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (Interp.real.withExt E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_lt (a := 1) D (l2.mono fun _ h => h) N).and_eventually
    (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using h3, ?_⟩
  have h4 := hv.1
  simp [evalF, evalArgsF]
  exact h4

theorem rule23_nonconstant_v2fractional_real : CRule.HoldsFX rule23_nonconstant.heads
    rule23_nonconstant .real :=
  ⟨by simp [Supported, rule23_nonconstant.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := readsDifferentiable_real (by simp [rule23_nonconstant.heads]) hE
    ⟨(rule23_nonconstant_thin dd (readsNonconstant_real (by simp [rule23_nonconstant.heads]) hE)).covers,
      rule23_nonconstant_reduction (.realWith E) (CoshCalc.realWith E)
        (readsDerivative_real (by simp [rule23_nonconstant.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rule23_nonconstant_offCutThin_real : rule23_nonconstant.OffCutThinReal rule23_nonconstant.heads := fun _ hE =>
  rule23_nonconstant_thin (readsDifferentiable_real (by simp [rule23_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule23_nonconstant.heads]) hE)

end

end OSR.Rubi.S7_2_6
