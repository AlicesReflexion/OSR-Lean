module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_9.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule51_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule51.conditions rule51.body rule51.result rule51.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule51, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rule51_v2fractional_real : CRule.HoldsFX rule51.heads rule51 .real :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_linear (Laws.realWith E)⟩

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  ⟨by simp [Supported, rule51.heads], fun E _ => rule51_linear (Laws.complexWith E)⟩

theorem rule52_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule52.conditions rule52.body rule52.result rule52.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule52, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  exact ⟨H1, H2⟩

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_linear (Laws.realWith E)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun E _ => rule52_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.2.1
  simp only [hdF, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b + a * I.cos (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.cos
      (c + d * x) = 0 => (L.fn.cosine_sum_of_sec (a := a) (b := b) (u := c + d * x)
      (L.fn.sec_ne _ H9) H10) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((F ^ k2 * (e + f * x) ^ k1 * b * I.fn .sec (c + d * x)) /
      ((a + b * I.fn .sec (c + d * x)) * (a * I.cos (c + d * x) + b))) (L.fn.cos_sec (c + d * x)) ?_
  have hx1 : I.fn .sec (c + d * x) ≠ 0 := (L.fn.sec_ne_zero H9)
  rw [show a * I.cos (c + d * x) + b = b + a * I.cos (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize I.fn .sec (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : b + a * X4 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_reduction (Laws.realWith E)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_reduction (Laws.complexWith E)⟩

theorem rule36_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.reduction (derivative% rule36) rfl (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.2.1
  simp only [hdF, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (c + d * x) = 0 => (L.fn.sine_sum_of_csc (a := a) (b := b) (u := c + d * x)
      (L.fn.csc_ne _ H9) H10) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((F ^ k2 * (e + f * x) ^ k1 * b * I.fn .csc (c + d * x)) /
      ((a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize I.fn .csc (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : b + a * X4 = D1 at *
  generalize eD2 : a + b * X3 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_reduction (Laws.realWith E)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_reduction (Laws.complexWith E)⟩

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.1.2.1
  have hdG : I.ext.fnDefined "G" [c + d * x] := hF.1.2.1
  simp only [hdF, hdG, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  generalize I.ext.fn "G" [c + d * x] = G at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := G) (e := (k3 : 𝕜)) (r := G ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : b + a * I.cos (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.cos
      (c + d * x) = 0 => (L.fn.cosine_sum_of_sec (a := a) (b := b) (u := c + d * x)
      (L.fn.sec_ne _ H11) H12) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((F ^ k2 * G ^ k3 * (e + f * x) ^ k1 * b * I.fn .sec (c + d * x)) /
      ((a + b * I.fn .sec (c + d * x)) * (a * I.cos (c + d * x) + b))) (L.fn.cos_sec (c + d * x)) ?_
  have hx1 : I.fn .sec (c + d * x) ≠ 0 := (L.fn.sec_ne_zero H11)
  rw [show a * I.cos (c + d * x) + b = b + a * I.cos (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize G ^ k3 = X3 at *
  generalize I.fn .sec (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_reduction (Laws.realWith E)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_reduction (Laws.complexWith E)⟩

theorem rule38_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.reduction (derivative% rule38) rfl (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  have hdF : I.ext.fnDefined "F" [c + d * x] := hF.1.1.2.1
  have hdG : I.ext.fnDefined "G" [c + d * x] := hF.1.2.1
  simp only [hdF, hdG, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "F" [c + d * x] = F at *
  generalize I.ext.fn "G" [c + d * x] = G at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (rfl)
  have hp2 := L.int_pow (v := F) (e := (k2 : 𝕜)) (r := F ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hp3 := L.int_pow (v := G) (e := (k3 : 𝕜)) (r := G ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : b + a * I.sin (c + d * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (c + d * x) = 0 => (L.fn.sine_sum_of_csc (a := a) (b := b) (u := c + d * x)
      (L.fn.csc_ne _ H11) H12) (by linear_combination h)) (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, ?_⟩
  refine eq_of_relation ((F ^ k2 * G ^ k3 * (e + f * x) ^ k1 * b * I.fn .csc (c + d * x)) /
      ((a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H11)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize (e + f * x) ^ k1 = X1 at *
  generalize F ^ k2 = X2 at *
  generalize G ^ k3 = X3 at *
  generalize I.fn .csc (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : b + a * X5 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_reduction (Laws.realWith E)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_7_9
