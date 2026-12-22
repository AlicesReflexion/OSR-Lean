module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_3List.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3List

end OSR.Rubi.S1_2_1_3List

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3List

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule46_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule46.conditions listRule46.body listRule46.result listRule46.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule46, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "c" = c,
      env "p" = p at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H7, H8⟩, hp1.1, H8⟩, H1, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + c * x ^ 2) p = X2 at *
  field_simp

theorem listRule46_v2fractional_real : CRule.HoldsFX listRule46.heads listRule46 .real :=
  ⟨by simp [Supported, listRule46.heads], fun E _ => listRule46_linear (Laws.realWith E)⟩

theorem listRule46_v2fractional_complex : CRule.HoldsFX listRule46.heads listRule46 .complex :=
  ⟨by simp [Supported, listRule46.heads], fun E _ => listRule46_linear (Laws.complexWith E)⟩

theorem listRule68_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule68.conditions listRule68.body listRule68.result listRule68.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule68, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨H7, H8⟩, ?_⟩
  ring

theorem listRule68_v2fractional_real : CRule.HoldsFX listRule68.heads listRule68 .real :=
  ⟨by simp [Supported, listRule68.heads], fun E _ => listRule68_linear (Laws.realWith E)⟩

theorem listRule68_v2fractional_complex : CRule.HoldsFX listRule68.heads listRule68 .complex :=
  ⟨by simp [Supported, listRule68.heads], fun E _ => listRule68_linear (Laws.complexWith E)⟩

theorem listRule69_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule69.conditions listRule69.body listRule69.result listRule69.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule69, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "c" = c at *
  obtain ⟨H1, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  refine ⟨⟨H6, H7⟩, ?_⟩
  ring

theorem listRule69_v2fractional_real : CRule.HoldsFX listRule69.heads listRule69 .real :=
  ⟨by simp [Supported, listRule69.heads], fun E _ => listRule69_linear (Laws.realWith E)⟩

theorem listRule69_v2fractional_complex : CRule.HoldsFX listRule69.heads listRule69 .complex :=
  ⟨by simp [Supported, listRule69.heads], fun E _ => listRule69_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_1_3List
