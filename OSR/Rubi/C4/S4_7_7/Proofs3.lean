module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedIntegrals
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule45_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := I.sin (d + e * x)) (e := (k1 : 𝕜)) (r := I.sin (d + e * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.cos (f + g * x)) (e := (k2 : 𝕜)) (r := I.cos (f + g * x) ^ k2) k2
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H6, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_linear (Laws.realWith E)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads], fun E _ => rule45_linear (Laws.complexWith E)⟩

theorem rule46_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule46, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "p" = p, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d,
      env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := I.sin (d + e * x)) (e := (k1 : 𝕜)) (r := I.sin (d + e * x) ^ k1) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := I.cos (f + g * x)) (e := (k2 : 𝕜)) (r := I.cos (f + g * x) ^ k2) k2
      (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨hp1.1, H7⟩, hp2.1, hp3.1⟩, ?_⟩
  ring

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_linear (Laws.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).2⟩

theorem listRule45_v2fractional_real : CRule.HoldsFX listRule45.heads listRule45 .real :=
  ⟨by simp [Supported, listRule45.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

theorem listRule45_v2fractional_complex : CRule.HoldsFX listRule45.heads listRule45 .complex :=
  ⟨by simp [Supported, listRule45.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

theorem listRule46_v2fractional_real : CRule.HoldsFX listRule46.heads listRule46 .real :=
  ⟨by simp [Supported, listRule46.heads], fun E _ =>
    shared_by_parts (PowerCalc.realWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

theorem listRule46_v2fractional_complex : CRule.HoldsFX listRule46.heads listRule46 .complex :=
  ⟨by simp [Supported, listRule46.heads], fun E _ =>
    shared_by_parts (PowerCalc.complexWith E) (fun env => env "f") (by decide) (by decide)
      (by decide) hasDerivAt_multiple fun env Φ v => (shared_term "f" (by decide) env Φ v).1⟩

end

end OSR.Rubi.S4_7_7
