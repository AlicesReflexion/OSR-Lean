module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_2.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

end OSR.Rubi.S1_2_1_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule74_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule74.conditions listRule74.body listRule74.result listRule74.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule74, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, ⟨k1, rfl⟩, -, -, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  exact ⟨H7, H8⟩

theorem listRule74_v2fractional_real : CRule.HoldsFX listRule74.heads listRule74 .real :=
  ⟨by simp [Supported, listRule74.heads], fun E _ => listRule74_linear (Laws.realWith E)⟩

theorem listRule74_v2fractional_complex : CRule.HoldsFX listRule74.heads listRule74 .complex :=
  ⟨by simp [Supported, listRule74.heads], fun E _ => listRule74_linear (Laws.complexWith E)⟩

theorem listRule75_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule75.conditions listRule75.body listRule75.result listRule75.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule75, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  exact ⟨H6, H7⟩

theorem listRule75_v2fractional_real : CRule.HoldsFX listRule75.heads listRule75 .real :=
  ⟨by simp [Supported, listRule75.heads], fun E _ => listRule75_linear (Laws.realWith E)⟩

theorem listRule75_v2fractional_complex : CRule.HoldsFX listRule75.heads listRule75 .complex :=
  ⟨by simp [Supported, listRule75.heads], fun E _ => listRule75_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_2_1_2
