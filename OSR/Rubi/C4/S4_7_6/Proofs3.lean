module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_6.Stated3
public import OSR.Toolkit.BracketMoves
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_6

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.reduction (derivative% rule28) rfl (by decide) fun env hc x hF => ?_
  simp only [rule28, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
  simp only [show env "a" + env "b" * x = env "b" * (env "d")⁻¹ * (env "c" + env "d" * x) by
    have hd : env "d" ≠ 0 := by tauto
    field_simp
    linear_combination -hc.2.2.2.2.1] at hF ⊢
  have hd : env "d" ≠ 0 := by tauto
  have hd₁ : P.powDefined (env "d") (-1) := by
    have := L.pow.int_defined (env "d") (-1) hd
    simpa using this
  have hd₂ : P.pow (env "d") (-1) = (env "d")⁻¹ := by
    have := L.pow.pow_int (env "d") (-1)
    simpa using this
  simp only [hd₂]
  exact ⟨by tauto, by ring1⟩

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_reduction (Laws.realWith E)⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S4_7_6
