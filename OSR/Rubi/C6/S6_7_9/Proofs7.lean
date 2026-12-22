module

public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_9.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

end OSR.Rubi.S6_7_9

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule21_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, H10, H11⟩

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_linear (Laws.realWith E)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads], fun E _ => rule21_linear (Laws.complexWith E)⟩

theorem rule22_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, H10, H11⟩

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_linear (Laws.realWith E)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads], fun E _ => rule22_linear (Laws.complexWith E)⟩

theorem rule35_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_linear (Laws.realWith E)⟩

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex :=
  ⟨by simp [Supported, rule35.heads], fun E _ => rule35_linear (Laws.complexWith E)⟩

theorem rule36_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule36, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  exact ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_linear (Laws.realWith E)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_linear (Laws.complexWith E)⟩

theorem rule53_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule53.conditions rule53.body rule53.result rule53.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_linear (Laws.realWith E)⟩

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  ⟨by simp [Supported, rule53.heads], fun E _ => rule53_linear (Laws.complexWith E)⟩

theorem rule54_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body rule54.result rule54.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule54, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "u2" = u2, env "u3" = u3, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  exact ⟨⟨H1, H2⟩, H3⟩

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨by simp [Supported, rule54.heads], fun E _ => rule54_linear (Laws.realWith E)⟩

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨by simp [Supported, rule54.heads], fun E _ => rule54_linear (Laws.complexWith E)⟩

theorem rule37_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  simp only [L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  have hx1 : I.fn .cosh (c + d * x) ≠ 0 := (L.fn.sech_ne _ H10)
  have hn1 : a * I.fn .cosh (c + d * x) + b ≠ 0 := fun h => H11 (by
    rw [show a + b * (I.fn .cosh (c + d * x))⁻¹ = (a * I.fn .cosh (c + d * x) + b)
        * (1 / I.fn .cosh (c + d
        * x)) by (generalize I.fn .cosh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .cosh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, L.cosh_defined _⟩, H8, hp2.1⟩, L.cosh_defined _, hn2⟩, ?_⟩
  generalize I.fn .cosh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_linear (NearLaws.realWith E)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads], fun E _ => rule37_linear (NearLaws.complexWith E)⟩

theorem rule38_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule38, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  simp only [L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  have hx1 : I.fn .sinh (c + d * x) ≠ 0 := (L.fn.csch_ne _ H10)
  have hn1 : a * I.fn .sinh (c + d * x) + b ≠ 0 := fun h => H11 (by
    rw [show a + b * (I.fn .sinh (c + d * x))⁻¹ = (a * I.fn .sinh (c + d * x) + b)
        * (1 / I.fn .sinh (c + d
        * x)) by (generalize I.fn .sinh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .sinh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, L.sinh_defined _⟩, H8, hp2.1⟩, L.sinh_defined _, hn2⟩, ?_⟩
  generalize I.fn .sinh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_linear (NearLaws.realWith E)⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_linear (NearLaws.complexWith E)⟩

theorem rule39_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  simp only [L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.ext.fn "G" [c + d * x]) (e := (k3 : 𝕜)) (r := I.ext.fn "G" [c + d
      * x] ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : I.fn .cosh (c + d * x) ≠ 0 := (L.fn.sech_ne _ H13)
  have hn1 : a * I.fn .cosh (c + d * x) + b ≠ 0 := fun h => H14 (by
    rw [show a + b * (I.fn .cosh (c + d * x))⁻¹ = (a * I.fn .cosh (c + d * x) + b)
        * (1 / I.fn .cosh (c + d
        * x)) by (generalize I.fn .cosh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .cosh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨hp1.1, L.cosh_defined _⟩, H9, hp2.1⟩, H11, hp3.1⟩, L.cosh_defined _, hn2⟩, ?_⟩
  generalize I.fn .cosh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize I.ext.fn "G" [c + d * x] = X3 at *
  generalize (e + f * x) ^ k1 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize X3 ^ k3 = X6 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_linear (NearLaws.realWith E)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_linear (NearLaws.complexWith E)⟩

theorem rule40_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule40, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "p" = p, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  simp only [L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨⟨H8, H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  have hp1 := L.int_pow (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.ext.fn "F" [c + d * x]) (e := (k2 : 𝕜)) (r := I.ext.fn "F" [c + d
      * x] ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.ext.fn "G" [c + d * x]) (e := (k3 : 𝕜)) (r := I.ext.fn "G" [c + d
      * x] ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : I.fn .sinh (c + d * x) ≠ 0 := (L.fn.csch_ne _ H13)
  have hn1 : a * I.fn .sinh (c + d * x) + b ≠ 0 := fun h => H14 (by
    rw [show a + b * (I.fn .sinh (c + d * x))⁻¹ = (a * I.fn .sinh (c + d * x) + b)
        * (1 / I.fn .sinh (c + d
        * x)) by (generalize I.fn .sinh (c + d * x) = X1 at *; field_simp), h, zero_mul])
  have hn2 : b + a * I.fn .sinh (c + d * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨⟨hp1.1, L.sinh_defined _⟩, H9, hp2.1⟩, H11, hp3.1⟩, L.sinh_defined _, hn2⟩, ?_⟩
  generalize I.fn .sinh (c + d * x) = X1 at *
  generalize I.ext.fn "F" [c + d * x] = X2 at *
  generalize I.ext.fn "G" [c + d * x] = X3 at *
  generalize (e + f * x) ^ k1 = X4 at *
  generalize X2 ^ k2 = X5 at *
  generalize X3 ^ k3 = X6 at *
  generalize eD1 : b + a * X1 = D1 at *
  generalize eD2 : a + b * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ => rule40_linear (NearLaws.realWith E)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads], fun E _ => rule40_linear (NearLaws.complexWith E)⟩

theorem rule64_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule64.conditions rule64.body rule64.result rule64.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule64, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.tanh_eq, L.cosh_add (I.ext.fn "w" [x]) k,
    L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (I.ext.fn "w" [x])
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.cosh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.sech_of _ (L.fn.tanh_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.cosh_defined _, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.tanh_ne _ H5)
  have hn1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .sinh (I.ext.fn "w" [x])
        * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ = I.fn .sinh (I.ext.fn "w" [x])
        * (1 / I.fn .cosh (I.ext.fn "w" [x])) by (generalize I.fn .sinh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .cosh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .cosh k / I.fn .sinh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rule64_v2fractional_real : CRule.HoldsFX rule64.heads rule64 .real :=
  ⟨by simp [Supported, rule64.heads], fun E _ => rule64_linear (NearLaws.realWith E)⟩

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex :=
  ⟨by simp [Supported, rule64.heads], fun E _ => rule64_linear (NearLaws.complexWith E)⟩

theorem rule65_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule65.conditions rule65.body rule65.result rule65.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule65, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.coth_eq, L.sinh_add (I.ext.fn "w" [x]) k,
    L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .cosh (I.ext.fn "w" [x])
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.csch_of _ (L.fn.coth_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.cosh_defined _, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.coth_ne _ H5)
  have hn1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .cosh (I.ext.fn "w" [x])
        * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ = I.fn .cosh (I.ext.fn "w" [x])
        * (1 / I.fn .sinh (I.ext.fn "w" [x])) by (generalize I.fn .cosh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .sinh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (-(P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .cosh k) / I.fn .cosh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rule65_v2fractional_real : CRule.HoldsFX rule65.heads rule65 .real :=
  ⟨by simp [Supported, rule65.heads], fun E _ => rule65_linear (NearLaws.realWith E)⟩

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex :=
  ⟨by simp [Supported, rule65.heads], fun E _ => rule65_linear (NearLaws.complexWith E)⟩

theorem rule66_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule66, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.coth_eq, L.cosh_add (I.ext.fn "w" [x]) k,
    L.fn.csch_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .cosh (I.ext.fn "w" [x])
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.cosh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.csch_of _ (L.fn.coth_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.sinh_defined _, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.coth_ne _ H5)
  have hn1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .cosh (I.ext.fn "w" [x])
        * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ = I.fn .cosh (I.ext.fn "w" [x])
        * (1 / I.fn .sinh (I.ext.fn "w" [x])) by (generalize I.fn .cosh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .sinh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (-(P.pow (I.fn .cosh (I.ext.fn "w" [x]) * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .sinh k) / I.fn .cosh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rule66_v2fractional_real : CRule.HoldsFX rule66.heads rule66 .real :=
  ⟨by simp [Supported, rule66.heads], fun E _ => rule66_linear (NearLaws.realWith E)⟩

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex :=
  ⟨by simp [Supported, rule66.heads], fun E _ => rule66_linear (NearLaws.complexWith E)⟩

theorem rule67_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule67.conditions rule67.body rule67.result rule67.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule67, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.tanh_eq, L.sinh_add (I.ext.fn "w" [x]) k,
    L.fn.sech_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := I.fn .sinh (I.ext.fn "w" [x])
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
      * (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, L.sinh_defined _⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, (L.fn.sech_of _ (L.fn.tanh_ne _ H5))⟩,
      ⟨H4, H5⟩, hp1.1⟩, L.sinh_defined _, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.tanh_ne _ H5)
  have hn1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show I.fn .sinh (I.ext.fn "w" [x])
        * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ = I.fn .sinh (I.ext.fn "w" [x])
        * (1 / I.fn .cosh (I.ext.fn "w" [x])) by (generalize I.fn .sinh (I.ext.fn "w" [x]) = X3 at *; generalize I.fn .cosh (I.ext.fn "w" [x]) = X2 at *; field_simp), h, zero_mul])
  linear_combination (norm := (field_simp; ring))
      (P.pow (I.fn .sinh (I.ext.fn "w" [x]) * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) n
          * I.fn .sinh k / I.fn .sinh (I.ext.fn "w" [x])) * L.fn.hsq (I.ext.fn "w" [x])

theorem rule67_v2fractional_real : CRule.HoldsFX rule67.heads rule67 .real :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule67_linear (NearLaws.realWith E)⟩

theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex :=
  ⟨by simp [Supported, rule67.heads], fun E _ => rule67_linear (NearLaws.complexWith E)⟩

theorem rule68_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule68.conditions rule68.body rule68.result rule68.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule68, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.sech_eq, L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.tanh_of _ (L.fn.sech_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.cosh_defined _, L.sinh_defined _⟩, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.sech_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .cosh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .sinh X1 = X4 at *
  generalize I.fn .cosh k = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp

theorem rule68_v2fractional_real : CRule.HoldsFX rule68.heads rule68 .real :=
  ⟨by simp [Supported, rule68.heads], fun E _ => rule68_linear (NearLaws.realWith E)⟩

theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex :=
  ⟨by simp [Supported, rule68.heads], fun E _ => rule68_linear (NearLaws.complexWith E)⟩

theorem rule69_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule69.conditions rule69.body rule69.result rule69.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule69, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.csch_eq, L.fn.coth_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.coth_of _ (L.fn.csch_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.cosh_defined _, L.sinh_defined _⟩, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.csch_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .sinh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh X1 = X4 at *
  generalize I.fn .cosh k = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp

theorem rule69_v2fractional_real : CRule.HoldsFX rule69.heads rule69 .real :=
  ⟨by simp [Supported, rule69.heads], fun E _ => rule69_linear (NearLaws.realWith E)⟩

theorem rule69_v2fractional_complex : CRule.HoldsFX rule69.heads rule69 .complex :=
  ⟨by simp [Supported, rule69.heads], fun E _ => rule69_linear (NearLaws.complexWith E)⟩

theorem rule70_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule70.conditions rule70.body rule70.result rule70.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule70, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.sinh_add (I.ext.fn "w" [x]) k, L.fn.csch_eq, L.fn.coth_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .sinh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .sinh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .sinh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.coth_of _ (L.fn.csch_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.sinh_defined _, L.cosh_defined _⟩, ?_⟩
  have hx1 : I.fn .sinh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.csch_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .sinh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh k = X4 at *
  generalize I.fn .cosh X1 = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp
  ring

theorem rule70_v2fractional_real : CRule.HoldsFX rule70.heads rule70 .real :=
  ⟨by simp [Supported, rule70.heads], fun E _ => rule70_linear (NearLaws.realWith E)⟩

theorem rule70_v2fractional_complex : CRule.HoldsFX rule70.heads rule70 .complex :=
  ⟨by simp [Supported, rule70.heads], fun E _ => rule70_linear (NearLaws.complexWith E)⟩

theorem rule71_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule71.conditions rule71.body rule71.result rule71.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule71, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "k" = k, env "n" = n at *
  obtain ⟨Hg1, H1⟩ := hc
  simp only [L.cosh_add (I.ext.fn "w" [x]) k, L.fn.sech_eq, L.fn.tanh_eq] at hF ⊢
  obtain ⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := (I.fn .cosh (I.ext.fn "w" [x]))⁻¹) (e := n + -1
      * 1) (r := P.pow (I.fn .cosh (I.ext.fn "w" [x]))⁻¹ n
      * (I.fn .cosh (I.ext.fn "w" [x]))⁻¹⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨H4, (L.fn.tanh_of _ (L.fn.sech_ne _ H5))⟩, ⟨H4, H5⟩, hp1.1⟩, ⟨H4, H5⟩, hp1.1⟩,
      ⟨L.sinh_defined _, L.cosh_defined _⟩, ?_⟩
  have hx1 : I.fn .cosh (I.ext.fn "w" [x]) ≠ 0 := (L.fn.sech_ne _ H5)
  generalize I.ext.fn "w" [x] = X1 at *
  generalize I.fn .cosh X1 = X2 at *
  generalize P.pow X2⁻¹ n = X3 at *
  generalize I.fn .cosh k = X4 at *
  generalize I.fn .sinh X1 = X5 at *
  generalize I.fn .sinh k = X6 at *
  field_simp
  ring

theorem rule71_v2fractional_real : CRule.HoldsFX rule71.heads rule71 .real :=
  ⟨by simp [Supported, rule71.heads], fun E _ => rule71_linear (NearLaws.realWith E)⟩

theorem rule71_v2fractional_complex : CRule.HoldsFX rule71.heads rule71 .complex :=
  ⟨by simp [Supported, rule71.heads], fun E _ => rule71_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S6_7_9
