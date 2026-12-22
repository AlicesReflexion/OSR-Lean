module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule2_v2fractional_real : CRule.HoldsFX listRule2.heads listRule2 .real :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  ⟨by simp [Supported, listRule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule13_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule13.x rule13.conditions rule13.body rule13.result
      rule13.integrals rule13.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  rat_of_two_div K (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc q v y w r => .root_one K r (.pow (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_base_pow K r))) (by decide))

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.denominator], fun E hE => rule13_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule13.heads]) _ rfl)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.denominator], fun E hE => rule13_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule13.heads]) _ rfl)⟩

end

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  refine ⟨⟨H4, H3⟩, ?_⟩
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun E _ => rule3_linear (Laws.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun E _ => rule3_linear (Laws.complexWith E)⟩

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  refine ⟨⟨H7, H5, H6⟩, ?_⟩
  ring

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ => rule6_linear (Laws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ], fun E _ => rule6_linear (Laws.complexWith E)⟩

theorem listRule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions listRule3.body listRule3.result listRule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨H5, H4⟩, ?_⟩
  ring

theorem listRule3_v2fractional_real : CRule.HoldsFX listRule3.heads listRule3 .real :=
  ⟨by simp [Supported, listRule3.heads, Heads.polyQ], fun E _ => listRule3_linear (Laws.realWith E)⟩

theorem listRule3_v2fractional_complex : CRule.HoldsFX listRule3.heads listRule3 .complex :=
  ⟨by simp [Supported, listRule3.heads, Heads.polyQ],
      fun E _ => listRule3_linear (Laws.complexWith E)⟩

theorem rule33_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨-, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  refine ⟨⟨⟨H6, H7⟩, H5⟩, ?_⟩
  ring

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ], fun E _ => rule33_linear (Laws.realWith E)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ], fun E _ => rule33_linear (Laws.complexWith E)⟩

theorem rule79_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79.conditions rule79.body rule79.result rule79.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule79, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "g" = g, env "d" = d, env "e" = e, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H8, hp1.1⟩, H12⟩, ?_⟩
  ring

theorem rule79_v2fractional_real : CRule.HoldsFX rule79.heads rule79 .real :=
  ⟨by simp [Supported, rule79.heads, Heads.polyQ], fun E _ => rule79_linear (Laws.realWith E)⟩

theorem rule79_v2fractional_complex : CRule.HoldsFX rule79.heads rule79 .complex :=
  ⟨by simp [Supported, rule79.heads, Heads.polyQ], fun E _ => rule79_linear (Laws.complexWith E)⟩

theorem rule80_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule80.conditions rule80.body rule80.result rule80.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule80, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "g" = g, env "d" = d, env "e" = e, env "n" = n,
      env "a" = a, env "c" = c at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨H10, H11⟩, ⟨H8, hp1.1⟩, H12⟩, ?_⟩
  ring

theorem rule80_v2fractional_real : CRule.HoldsFX rule80.heads rule80 .real :=
  ⟨by simp [Supported, rule80.heads, Heads.polyQ], fun E _ => rule80_linear (Laws.realWith E)⟩

theorem rule80_v2fractional_complex : CRule.HoldsFX rule80.heads rule80 .complex :=
  ⟨by simp [Supported, rule80.heads, Heads.polyQ], fun E _ => rule80_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S2_3
