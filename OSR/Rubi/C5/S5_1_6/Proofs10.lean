module

public import OSR.Rubi.C5.S5_1_6.Proofs5
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffCutThin
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: rules for `arcsin(u)` and `arccos(u)` over ℝ, inside the domain (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 f(u)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi.S5_1_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule38` over ℝ, off the end points of the domain of `arcsin`, where the inner function is
differentiable and not constant. -/
def rule38_nonconstant : CRule := {rule38 with
  id := rule38.id ++ "_nonconstant"
  conditions := rule38.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arcsin (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rule38_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule38_nonconstant_reduction {E : Ext ℝ} (L : Laws (Interp.real.withExt E) (PowerExt.realWith E))
    (ic : InvCalc (Interp.real.withExt E))
    (rd : ReadsDerivative (Interp.real.withExt E)) (dd : ReadsDifferentiable (Interp.real.withExt E)) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule38_nonconstant.conditions
      (cutAway rule38_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rule38_nonconstant.result rule38_nonconstant.integrals := by
  refine L.reduction_near_cut (derivative% rule38_nonconstant) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rule38_nonconstant, rule38, onFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * (Interp.real.withExt E).ext.fn "u" [x] ^ 2 = 1 - (Interp.real.withExt E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr h1
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arcsin ic hf h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rule38_nonconstant_thin {E : Ext ℝ} (dd : ReadsDifferentiable (Interp.real.withExt E))
    (dn : ReadsNonconstant (Interp.real.withExt E)) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule38_nonconstant.conditions
      rule38_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      rule38_nonconstant.body → E.fnDefined "u" [v] := fun v h => by
    simp [rule38_nonconstant, rule38, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rule38_nonconstant, rule38, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht'
  obtain ⟨⟨-, d⟩, -, n⟩ := hc
  obtain ⟨l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (Interp.real.withExt E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith, sub_eq_add_neg]

theorem rule38_nonconstant_v2fractional_real : CRule.HoldsFX rule38_nonconstant.heads
    rule38_nonconstant .real :=
  ⟨by simp [Supported, rule38_nonconstant.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := readsDifferentiable_real (by simp [rule38_nonconstant.heads]) hE
    ⟨(rule38_nonconstant_thin dd (readsNonconstant_real (by simp [rule38_nonconstant.heads]) hE)).covers,
      rule38_nonconstant_reduction (.realWith E) (InvCalc.realWith E)
        (readsDerivative_real (by simp [rule38_nonconstant.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rule38_nonconstant_offCutThin_real : rule38_nonconstant.OffCutThinReal rule38_nonconstant.heads := fun _ hE =>
  rule38_nonconstant_thin (readsDifferentiable_real (by simp [rule38_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule38_nonconstant.heads]) hE)

/-- `rule39` over ℝ, off the end points of the domain of `arccos`, where the inner function is
differentiable and not constant. -/
def rule39_nonconstant : CRule := {rule39 with
  id := rule39.id ++ "_nonconstant"
  conditions := rule39.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccos (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rule39_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule39_nonconstant_reduction {E : Ext ℝ} (L : Laws (Interp.real.withExt E) (PowerExt.realWith E))
    (ic : InvCalc (Interp.real.withExt E))
    (rd : ReadsDerivative (Interp.real.withExt E)) (dd : ReadsDifferentiable (Interp.real.withExt E)) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule39_nonconstant.conditions
      (cutAway rule39_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rule39_nonconstant.result rule39_nonconstant.integrals := by
  refine L.reduction_near_cut (derivative% rule39_nonconstant) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rule39_nonconstant, rule39, onFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * (Interp.real.withExt E).ext.fn "u" [x] ^ 2 = 1 - (Interp.real.withExt E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr h1
  rw [he1]
  refine ⟨⟨k1, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.arccos ic hf h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  ring

theorem rule39_nonconstant_thin {E : Ext ℝ} (dd : ReadsDifferentiable (Interp.real.withExt E))
    (dn : ReadsNonconstant (Interp.real.withExt E)) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule39_nonconstant.conditions
      rule39_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      rule39_nonconstant.body → E.fnDefined "u" [v] := fun v h => by
    simp [rule39_nonconstant, rule39, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rule39_nonconstant, rule39, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht'
  obtain ⟨⟨-, d⟩, -, n⟩ := hc
  obtain ⟨l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (Interp.real.withExt E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith, sub_eq_add_neg]

theorem rule39_nonconstant_v2fractional_real : CRule.HoldsFX rule39_nonconstant.heads
    rule39_nonconstant .real :=
  ⟨by simp [Supported, rule39_nonconstant.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := readsDifferentiable_real (by simp [rule39_nonconstant.heads]) hE
    ⟨(rule39_nonconstant_thin dd (readsNonconstant_real (by simp [rule39_nonconstant.heads]) hE)).covers,
      rule39_nonconstant_reduction (.realWith E) (InvCalc.realWith E)
        (readsDerivative_real (by simp [rule39_nonconstant.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rule39_nonconstant_offCutThin_real : rule39_nonconstant.OffCutThinReal rule39_nonconstant.heads := fun _ hE =>
  rule39_nonconstant_thin (readsDifferentiable_real (by simp [rule39_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule39_nonconstant.heads]) hE)

/-- `rule40` over ℝ, off the end points of the domain of `arcsin`, where the inner function is
differentiable and not constant. -/
def rule40_nonconstant : CRule := {rule40 with
  id := rule40.id ++ "_nonconstant"
  conditions := rule40.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arcsin (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rule40_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule40_nonconstant_reduction {E : Ext ℝ} (L : Laws (Interp.real.withExt E) (PowerExt.realWith E))
    (ic : InvCalc (Interp.real.withExt E))
    (rd : ReadsDerivative (Interp.real.withExt E)) (dd : ReadsDifferentiable (Interp.real.withExt E)) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule40_nonconstant.conditions
      (cutAway rule40_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rule40_nonconstant.result rule40_nonconstant.integrals := by
  refine L.reduction_near_cut (derivative% rule40_nonconstant) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rule40_nonconstant, rule40, onFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ hf
  have he1 : 1 + -1 * (Interp.real.withExt E).ext.fn "u" [x] ^ 2 = 1 - (Interp.real.withExt E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr h1
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arcsin ic hf
      h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination ((PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * ((Interp.real.withExt E).fn .arcsin)
      ((Interp.real.withExt E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule40_nonconstant_thin {E : Ext ℝ} (dd : ReadsDifferentiable (Interp.real.withExt E))
    (dn : ReadsNonconstant (Interp.real.withExt E)) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule40_nonconstant.conditions
      rule40_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      rule40_nonconstant.body → E.fnDefined "u" [v] := fun v h => by
    simp [rule40_nonconstant, rule40, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rule40_nonconstant, rule40, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht'
  obtain ⟨-, -, -, -, ⟨-, d⟩, -, n⟩ := hc
  obtain ⟨-, l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (Interp.real.withExt E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith, sub_eq_add_neg]

theorem rule40_nonconstant_v2fractional_real : CRule.HoldsFX rule40_nonconstant.heads
    rule40_nonconstant .real :=
  ⟨by simp [Supported, rule40_nonconstant.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := readsDifferentiable_real (by simp [rule40_nonconstant.heads]) hE
    ⟨(rule40_nonconstant_thin dd (readsNonconstant_real (by simp [rule40_nonconstant.heads]) hE)).covers,
      rule40_nonconstant_reduction (.realWith E) (InvCalc.realWith E)
        (readsDerivative_real (by simp [rule40_nonconstant.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rule40_nonconstant_offCutThin_real : rule40_nonconstant.OffCutThinReal rule40_nonconstant.heads := fun _ hE =>
  rule40_nonconstant_thin (readsDifferentiable_real (by simp [rule40_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule40_nonconstant.heads]) hE)

/-- `rule41` over ℝ, off the end points of the domain of `arccos`, where the inner function is
differentiable and not constant. -/
def rule41_nonconstant : CRule := {rule41 with
  id := rule41.id ++ "_nonconstant"
  conditions := rule41.conditions ++ onFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol]
    [((.fn "u" (.args [.var "x"])), .app1 .arccos (.fn "u" (.args [.var "x"])))]
  offCutReal := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))]}

noncomputable def rule41_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule41_nonconstant_reduction {E : Ext ℝ} (L : Laws (Interp.real.withExt E) (PowerExt.realWith E))
    (ic : InvCalc (Interp.real.withExt E))
    (rd : ReadsDerivative (Interp.real.withExt E)) (dd : ReadsDifferentiable (Interp.real.withExt E)) :
    AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule41_nonconstant.conditions
      (cutAway rule41_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))])
        rule41_nonconstant.result rule41_nonconstant.integrals := by
  refine L.reduction_near_cut (derivative% rule41_nonconstant) rfl
      (by decide) fun env hc x hF hN hC => ?_
  replace hC := hC.mono fun v h => h _ List.mem_cons_self
  have h1 : 1 - E.fn "u" [x] ^ 2 ≠ 0 := by
    have h1 := hC.self_of_nhds.2.ne'
    simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith] at h1
    exact fun h => h1 (by linear_combination h)
  simp only [rule41_nonconstant, rule41, onFunctions, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hf)
  have he1 : 1 + -1 * (Interp.real.withExt E).ext.fn "u" [x] ^ 2 = 1 - (Interp.real.withExt E).ext.fn "u" [x] ^ 2 := by ring
  have h0 := L.root_ne hr h1
  rw [he1]
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1)
    (r := (PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m") * (env "c" + env "d" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "c" + env "d" * x) (e := env "m" + 1 + -1)
    (r := (PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨⟨hu, hr⟩, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.arccos ic hf
      h1 rfl⟩, ?_⟩
  simp only [← sub_eq_add_neg]
  linear_combination ((PowerExt.realWith E).pow (env "c" + env "d" * x) (env "m") * (env "a" + env "b" * ((Interp.real.withExt E).fn .arccos)
      ((Interp.real.withExt E).ext.fn "u" [x]))) * mul_inv_cancel₀ hdm

theorem rule41_nonconstant_thin {E : Ext ℝ} (dd : ReadsDifferentiable (Interp.real.withExt E))
    (dn : ReadsNonconstant (Interp.real.withExt E)) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule41_nonconstant.conditions
      rule41_nonconstant.body [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [.var "x"])) (.int 2))))] := by
  intro env hc t ht
  have h3 : ∀ v, DefinedF (Interp.real.withExt E) (PowerExt.realWith E) (Function.update env "x" v)
      rule41_nonconstant.body → E.fnDefined "u" [v] := fun v h => by
    simp [rule41_nonconstant, rule41, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
    first | exact h.1 | exact h.2.1
  have ht' := ht
  simp [rule41_nonconstant, rule41, onFunctions, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalFns, eval, evalArgs,
    Defined, DefinedArgs, DefinedSomewhere, dd _, dn _] at hc ht'
  obtain ⟨-, -, -, -, ⟨-, d⟩, -, n⟩ := hc
  obtain ⟨-, l1, l2⟩ := ht'
  have D : ∀ᶠ v in 𝓝 t, ContinuousAt (fun v => (Interp.real.withExt E).ext.fn "u" [v]) v := by
    filter_upwards [eventually_eventually_nhds.2 l1, eventually_eventually_nhds.2 l2] with v l1 l2
    exact (d v l1 l2).continuousAt
  have N := Filter.not_eventually.2 (n t l1 l2)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D
    (l2.mono fun _ h => h) N).and_eventually (eventually_eventually_nhds.2 ht)).mono fun s hs =>
    (hs.1.and hs.2).mono fun v hv => (definedF_cutAway_real _ _).2 ⟨hv.2, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  have h3 := (h3 v hv.2)
  refine ⟨by simpa [DefinedF, DefinedArgsF, evalF, evalArgsF, Interp.withExt] using h3, ?_⟩
  have h4 : -1 < E.fn "u" [v] ∧ E.fn "u" [v] < 1 := hv.1
  have h5 : 0 < 1 - E.fn "u" [v] ^ 2 := by nlinarith [h4.1, h4.2]
  refine h5.trans_eq ?_
  simp [evalF, evalArgsF, Interp.withExt, PowerExt.realWith, sub_eq_add_neg]

theorem rule41_nonconstant_v2fractional_real : CRule.HoldsFX rule41_nonconstant.heads
    rule41_nonconstant .real :=
  ⟨by simp [Supported, rule41_nonconstant.heads, Heads.derivative, Heads.differentiable,
      Heads.nonconstant, Heads.nonconstantSymbol], fun E hE =>
    have dd := readsDifferentiable_real (by simp [rule41_nonconstant.heads]) hE
    ⟨(rule41_nonconstant_thin dd (readsNonconstant_real (by simp [rule41_nonconstant.heads]) hE)).covers,
      rule41_nonconstant_reduction (.realWith E) (InvCalc.realWith E)
        (readsDerivative_real (by simp [rule41_nonconstant.heads]) hE) dd⟩⟩

/-- No interval is left out. -/
theorem rule41_nonconstant_offCutThin_real : rule41_nonconstant.OffCutThinReal rule41_nonconstant.heads := fun _ hE =>
  rule41_nonconstant_thin (readsDifferentiable_real (by simp [rule41_nonconstant.heads]) hE)
    (readsNonconstant_real (by simp [rule41_nonconstant.heads]) hE)

end

end OSR.Rubi.S5_1_6
