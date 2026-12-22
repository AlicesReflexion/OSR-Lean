module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_3.Stated6
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

end OSR.Rubi.S1_1_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule5_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  exact ⟨H7, H8⟩

theorem rule5_fractional_real : rule5.HoldsF .real := rule5_linear Laws.real

theorem rule5_fractional_complex : rule5.HoldsF .complex := rule5_linear Laws.complex

theorem listRule5_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule5, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨H1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  exact ⟨H8, H9⟩

theorem listRule5_fractional_real : listRule5.HoldsF .real := listRule5_linear Laws.real

theorem listRule5_fractional_complex : listRule5.HoldsF .complex := listRule5_linear Laws.complex

theorem rule17_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p,
      env "a" = a, env "b" = b at *
  obtain ⟨-, -, -, -, -, -, -, -, hk0, k, hk⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have p1 := L.shift (e := p + -1 * (k : 𝕜)) 1 (-k) h2 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  rw [hk, p1.2, p2.2]
  refine ⟨⟨⟨hk0, p1.1⟩, ⟨h1, hk0, p2.1⟩, h3⟩, ?_⟩
  have h5 := zpow_ne_zero k h4
  rw [zpow_one, zpow_neg]
  field_simp

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_linear (NearLaws.realWith E)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun E _ => rule17_linear (NearLaws.complexWith E)⟩

theorem listRule16_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule16.conditions listRule16.body listRule16.result listRule16.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p,
      env "a" = a, env "b" = b at *
  obtain ⟨-, -, -, -, -, -, -, -, hk0, k, hk⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have p1 := L.shift (e := p + -1 * (k : 𝕜)) 1 (-k) h2 rfl (by push_cast; ring) rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  rw [hk, p1.2, p2.2]
  refine ⟨⟨⟨hk0, p1.1⟩, ⟨h1, hk0, p2.1⟩, h3⟩, ?_⟩
  have h5 := zpow_ne_zero k h4
  rw [zpow_one, zpow_neg]
  field_simp

theorem listRule16_v2fractional_real : CRule.HoldsFX listRule16.heads listRule16 .real :=
  ⟨by simp [Supported, listRule16.heads], fun E _ => listRule16_linear (NearLaws.realWith E)⟩

theorem listRule16_v2fractional_complex : CRule.HoldsFX listRule16.heads listRule16 .complex :=
  ⟨by simp [Supported, listRule16.heads], fun E _ => listRule16_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_3
