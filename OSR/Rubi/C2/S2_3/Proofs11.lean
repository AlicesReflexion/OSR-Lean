module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C2.S2_3.Stated7
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S2_3

end OSR.Rubi.S2_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S2_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule63_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "p" = p, env "c" = c, env "d" = d, env "v0" = v0,
      env "v1" = v1, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have hn1 : P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp1 := L.int_pow (v := a + b * P.pow F (u0 + u1
      * x)) (e := (k1 : 𝕜)) (r := (P.pow F (u0 + u1 * x) * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * P.pow F (u0 + u1 * x) = (P.pow F (u0 + u1 * x) * b + a) by ring, ])
  have hn2 : P.pow F (v0 + v1 * x)
      * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hp2 := L.int_pow (v := c + d * P.pow F (v0 + v1
      * x)) (e := (k2 : 𝕜)) (r := (P.pow F (v0 + v1 * x) * d + c) ^ k2) k2 (L.pow.ne_zero _ _ H14)
      (by ring) (by
      rw [show c + d * P.pow F (v0 + v1 * x) = (P.pow F (v0 + v1 * x) * d + c) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H10, ⟨H11, hp1.1⟩, H13, hp2.1⟩, ?_⟩
  ring

theorem rule63_v2fractional_real : CRule.HoldsFX rule63.heads rule63 .real :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_linear (Laws.realWith E)⟩

theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_linear (Laws.complexWith E)⟩

theorem listRule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule4.conditions listRule4.body listRule4.result listRule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  exact ⟨⟨H5, H6, H7⟩, H8⟩

theorem listRule4_v2fractional_real : CRule.HoldsFX listRule4.heads listRule4 .real :=
  ⟨by simp [Supported, listRule4.heads, Heads.polyQ], fun E _ => listRule4_linear (Laws.realWith E)⟩

theorem listRule4_v2fractional_complex : CRule.HoldsFX listRule4.heads listRule4 .complex :=
  ⟨by simp [Supported, listRule4.heads, Heads.polyQ],
      fun E _ => listRule4_linear (Laws.complexWith E)⟩

theorem listRule5_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule5.conditions listRule5.body listRule5.result listRule5.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule5, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "F" = F, env "c" = c, env "v0" = v0, env "v1" = v1 at *
  obtain ⟨-, ⟨k1, rfl⟩, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := I.ext.fn "u" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "u" [x] ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨H8, H5, H6, hp1.1⟩, ?_⟩
  ring

theorem listRule5_v2fractional_real : CRule.HoldsFX listRule5.heads listRule5 .real :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ], fun E _ => listRule5_linear (Laws.realWith E)⟩

theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ],
      fun E _ => listRule5_linear (Laws.complexWith E)⟩

theorem listRule30_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule30.conditions listRule30.body listRule30.result listRule30.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule30, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨-, H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  exact ⟨H3, H4, H5⟩

theorem listRule30_v2fractional_real : CRule.HoldsFX listRule30.heads listRule30 .real :=
  ⟨by simp [Supported, listRule30.heads, Heads.polyQ],
      fun E _ => listRule30_linear (Laws.realWith E)⟩

theorem listRule30_v2fractional_complex : CRule.HoldsFX listRule30.heads listRule30 .complex :=
  ⟨by simp [Supported, listRule30.heads, Heads.polyQ],
      fun E _ => listRule30_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S2_3
