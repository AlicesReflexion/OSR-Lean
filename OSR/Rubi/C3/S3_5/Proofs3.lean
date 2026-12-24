module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_5.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule31` where the inner function is differentiable. -/
def rule31_differentiable : CRule := {rule31 with
  id := rule31.id ++ "_differentiable"
  conditions := rule31.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule31_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule31_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule31_differentiable.conditions rule31_differentiable.body
        rule31_differentiable.result rule31_differentiable.integrals := by
  refine L.reduction_near (derivative% rule31_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule31_differentiable, rule31, List.cons_append, List.nil_append, Conds, CondVal,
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
  obtain ⟨k1, k2⟩ := rd.inner hi hN ((dd _).1 hc.2 x hN)
  have h0 := lc.ln_ne _ hf
  refine ⟨⟨k1, ⟨hu, h0⟩⟩, ⟨⟨hu, hf⟩, k2, FnDeriv.ln lc hf rfl⟩, ?_⟩
  ring

theorem rule31_differentiable_v2fractional_real : CRule.HoldsFX rule31_differentiable.heads
    rule31_differentiable .real :=
  ⟨by simp [Supported, rule31_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule31_differentiable_reduction (.realWith E) (LogCalc.realWith E) (.lnReal E)
      (readsDerivative_real (by simp [rule31_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule31_differentiable.heads]) hE)⟩

/-- `rule34` where the inner function is differentiable. -/
def rule34_differentiable : CRule := {rule34 with
  id := rule34.id ++ "_differentiable"
  conditions := rule34.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule34_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule34_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule34_differentiable.conditions rule34_differentiable.body
        rule34_differentiable.result rule34_differentiable.integrals := by
  refine L.reduction_near (derivative% rule34_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule34_differentiable, rule34, List.cons_append, List.nil_append, Conds, CondVal,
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
  have hcd := hc.2.2.2.2
  have H1 := hc.1
  have H2 := hc.2.1
  have hP := hF.1
  have hF' := hF.2
  have hN' := hN.mono fun v h => h.2
  have hf := hF'.2
  have hu := hF'.1
  obtain ⟨k1, k2⟩ := rd.inner hi hN' ((dd _).1 hcd x hN')
  have h0 := lc.ln_ne _ hf
  have hm : env "m" + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp := L.shift (v := env "a" + env "b" * x) (e := env "m" + 1)
    (r := P.pow (env "a" + env "b" * x) (env "m") * (env "a" + env "b" * x)) 1 1 hP rfl
    (by push_cast; ring) (by simp only [zpow_one])
  have hq := L.shift (v := env "a" + env "b" * x) (e := env "m" + 1 + -1)
    (r := P.pow (env "a" + env "b" * x) (env "m")) 1 0 hP rfl
    (by push_cast; ring) (by simp only [zpow_one, zpow_zero, mul_one])
  have hdm := mul_ne_zero H2 hm
  simp only [hp.2, hq.2]
  refine ⟨⟨⟨hp.1, k1⟩, ⟨hu, h0⟩⟩, ⟨⟨⟨⟨hp.1, hF'⟩, hdm⟩, hdm⟩, k2, FnDeriv.ln lc hf rfl⟩, ?_⟩
  linear_combination (P.pow (env "a" + env "b" * x) (env "m") * (I.ln (I.ext.fn "u"
      [x]))) * mul_inv_cancel₀ hdm

theorem rule34_differentiable_v2fractional_real : CRule.HoldsFX rule34_differentiable.heads
    rule34_differentiable .real :=
  ⟨by simp [Supported, rule34_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule34_differentiable_reduction (.realWith E) (LogCalc.realWith E) (.lnReal E)
      (readsDerivative_real (by simp [rule34_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule34_differentiable.heads]) hE)⟩

/-- `rule39` where the inner function is differentiable. -/
def rule39_differentiable : CRule := {rule39 with
  id := rule39.id ++ "_differentiable"
  conditions := rule39.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .ln (.fn "w" (.args
      [(.var "x")])))))]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add (.app1 .ln (.fn "w" (.args
        [(.var "x")]))) (.app2 .mul (.int 0) (.app1 .ln (.fn "v" (.args [(.var "x")])))))]) (.args
        [])]}

noncomputable def rule39_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule39_differentiable_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule39_differentiable.conditions rule39_differentiable.body
        rule39_differentiable.result rule39_differentiable.integrals := by
  refine L.reduction_near (derivative% rule39_differentiable) rfl
      (by decide) fun env hc x hF hN => ?_
  simp only [rule39_differentiable, rule39, List.cons_append, List.nil_append, Conds, CondVal,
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
  obtain ⟨⟨-, hc1⟩, -, hc2⟩ := hc
  obtain ⟨k1, k2⟩ := rd.inner hi (hN.mono fun _ h => h.1) ((dd _).1 hc1 x hN)
  obtain ⟨k3, k4⟩ := rd.inner hi (hN.mono fun _ h => h.2)
    ((dd _).1 hc2 x (hN.mono fun _ h => ⟨h.2, h.1⟩))
  have hw0 := lc.ln_ne _ hF.2.2
  have hF' := hF.1
  have hf := hF'.2
  have hu := hF'.1
  have h0 := lc.ln_ne _ hf
  refine ⟨⟨⟨⟨hF.2, k1⟩, hu, h0⟩, ⟨hF', k3⟩, hF.2.1, hw0⟩, ⟨hF, ⟨k2, FnDeriv.ln lc hf rfl⟩, k4,
    FnDeriv.ln lc hF.2.2 rfl⟩, ?_⟩
  ring

theorem rule39_differentiable_v2fractional_real : CRule.HoldsFX rule39_differentiable.heads
    rule39_differentiable .real :=
  ⟨by simp [Supported, rule39_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule39_differentiable_reduction (.realWith E) (LogCalc.realWith E) (.lnReal E)
      (readsDerivative_real (by simp [rule39_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule39_differentiable.heads]) hE)⟩

/-- `rule36` where the inner function is differentiable. -/
def rule36_differentiable : CRule := {rule36 with
  id := rule36.id ++ "_differentiable"
  conditions := rule36.conditions ++ [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app1 .ln
      (.fn "u" (.args [(.var "x")])))]) (.args [])]}

noncomputable def rule36_differentiable.heads : List OSR.HeadSem := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rule36_differentiable_reduction (K : PowerCalc I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (he : ∀ u p, I.lnDefined u → P.powDefined u p ∧ P.pow u p = I.exp (I.ln u * p))
    (hx : ∀ v, HasDerivAt I.exp (I.exp v) v)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule36_differentiable.conditions rule36_differentiable.body
        rule36_differentiable.result rule36_differentiable.integrals := by
  intro env hc t hN
  simp only [rule36_differentiable, rule36, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.map_cons, List.map_nil, recEnv, List.mem_cons,
        or_false,
    forall_eq_or_imp, forall_eq, CondF, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined,
        DefinedArgs, DefinedArgsF,
    DefinedF, DefinedSomewhere, (dd _)] at hc hN ⊢
  have hN' : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
      hN.mono fun v hv => hv.2
  obtain ⟨ha', -, hdu⟩ := hc
  have ha : env "a" ≠ 0 := by simpa using ha'
  obtain ⟨-, k2, -⟩ := rd.inner hi hN' (hdu t hN')
  have hk := (eventually_eventually_nhds.2 hN').mono fun v hv => (rd.inner hi hv (hdu v hv)).1
  have hU0 := lc.ln_ne _ hN'.self_of_nhds.2
  have hl := chain (f := fun v => I.ext.fn "u" [v]) (lc.ln _ hN'.self_of_nhds.2) k2
  have hm := hl.fun_mul ((hasDerivAt_id' t).const_mul (env "a"))
  have hp := (chain (f := fun v => I.ln (I.ext.fn "u" [v]) * (env "a" * v))
      (hx _) hm).congr_of_eventuallyEq
    (hN'.mono fun v hv => (he _ (env "a" * v) hv.2).2)
  rw [← (he _ _ hN'.self_of_nhds.2).2] at hp
  have hs : P.pow (I.ext.fn "u" [t]) (env "a" * t + -1) =
      P.pow (I.ext.fn "u" [t]) (env "a" * t) * (I.ext.fn "u" [t])⁻¹ := by
    simpa using K.pow_add_int _ (env "a" * t) (-1) hU0
  constructor
  · filter_upwards [hN', hk] with v hv hkv
    exact ⟨⟨hv.1, .inr (he _ _ hv.2).1⟩, hkv⟩
  · intro Φ hΦ
    constructor
    · filter_upwards [hN] with v hv
      exact ⟨hv.1, .inl ⟨rfl, -1, I.toInt?_cast _, fun _ => ha⟩⟩
    · refine ((hp.mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
      push_cast
      rw [show env "a" * t + -1 * 1 = env "a" * t + -1 by ring]
      rw [K.pow_neg_one, mul_one, hs]
      field_simp
      ring

theorem rule36_differentiable_v2fractional_real : CRule.HoldsFX rule36_differentiable.heads
    rule36_differentiable .real :=
  ⟨by simp [Supported, rule36_differentiable.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule36_differentiable_reduction (PowerCalc.realWith E) (LogCalc.realWith E)
        (.lnReal E)
      (fun u p hu => ⟨.inl hu, Real.rpow_def_of_pos hu p⟩) Real.hasDerivAt_exp
      (readsDerivative_real (by simp [rule36_differentiable.heads]) hE) (readsDifferentiable_real
          (by simp [rule36_differentiable.heads]) hE)⟩

end

end OSR.Rubi.S3_5
