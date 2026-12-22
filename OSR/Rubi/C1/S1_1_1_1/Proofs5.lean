module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_1.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_1

end OSR.Rubi.S1_1_1_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, ⟨⟨H4, H5⟩, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := (a + b)
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (e := I.ext.fn "p" [x]) (r := P.pow (a
      * I.ext.fn "v" [x] + b
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (I.ext.fn "p" [x])) 1 0 H8 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H3, ⟨H5, H6⟩, H7, hp1.1⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_linear (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_linear (Laws.complexWith E)⟩

theorem rule8_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨-, -, H1⟩ := hc
  obtain ⟨H2, H3, H4⟩ := hF
  exact ⟨H2, H3, H4⟩

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => rule8_linear (Laws.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => rule8_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_1
