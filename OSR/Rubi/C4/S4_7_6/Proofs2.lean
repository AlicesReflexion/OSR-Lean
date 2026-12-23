module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_6.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := I.sin (a + b * x)) (e := (k1 : 𝕜)) (r := I.sin (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.cos (a + b * x)) (e := (k2 : 𝕜)) (r := I.cos (a + b * x) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H4, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_linear (Laws.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads], fun E _ => rule3_linear (Laws.complexWith E)⟩

theorem rule25_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f * x) ^ k3) k3
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.sin (a + b * x)) (e := (k1 : 𝕜)) (r := I.sin (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := I.sin (c + d * x)) (e := (k2 : 𝕜)) (r := I.sin (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, hp2.1, hp3.1⟩, ?_⟩
  ring

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_linear (Laws.realWith E)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads], fun E _ => rule25_linear (Laws.complexWith E)⟩

theorem rule26_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k3 : 𝕜)) (r := (e + f * x) ^ k3) k3
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.cos (a + b * x)) (e := (k1 : 𝕜)) (r := I.cos (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨hp1.1, hp2.1, hp3.1⟩, ?_⟩
  ring

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_linear (Laws.realWith E)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads], fun E _ => rule26_linear (Laws.complexWith E)⟩

theorem rule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := I.sin (a + b * x)) (e := (k1 : 𝕜)) (r := I.sin (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.cos (c + d * x)) (e := (k2 : 𝕜)) (r := I.cos (c + d * x) ^ k2) k2
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H5, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_linear (Laws.realWith E)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads], fun E _ => rule27_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).2⟩

theorem listRule26_v2fractional_real : CRule.HoldsFX listRule26.heads listRule26 .real :=
  ⟨by simp [Supported, listRule26.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule26_v2fractional_complex : CRule.HoldsFX listRule26.heads listRule26 .complex :=
  ⟨by simp [Supported, listRule26.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule27_v2fractional_real : CRule.HoldsFX listRule27.heads listRule27 .real :=
  ⟨by simp [Supported, listRule27.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule27_v2fractional_complex : CRule.HoldsFX listRule27.heads listRule27 .complex :=
  ⟨by simp [Supported, listRule27.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule28_v2fractional_real : CRule.HoldsFX listRule28.heads listRule28 .real :=
  ⟨by simp [Supported, listRule28.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

theorem listRule28_v2fractional_complex : CRule.HoldsFX listRule28.heads listRule28 .complex :=
  ⟨by simp [Supported, listRule28.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "d") (by decide) (by decide)
      (by decide) hasDerivAt_linear_factor fun env Φ v => (shared_term "d" (by decide) env Φ v).1⟩

end

end OSR.Rubi.S4_7_6
