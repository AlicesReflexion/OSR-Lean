module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_9.Stated2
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

theorem rule86_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule86.conditions rule86.body rule86.result rule86.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule86, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2⟩ := hc
  obtain ⟨⟨H3, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.int_pow (v := I.fn .sinh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .sinh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .sinh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .sinh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H3, ⟨L.sinh_defined _, hp1.1⟩, L.sinh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rule86_v2fractional_real : CRule.HoldsFX rule86.heads rule86 .real :=
  ⟨by simp [Supported, rule86.heads], fun E _ => rule86_linear (Laws.realWith E)⟩

theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  ⟨by simp [Supported, rule86.heads], fun E _ => rule86_linear (Laws.complexWith E)⟩

theorem rule87_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule87.conditions rule87.body rule87.result rule87.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule87, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1, H2⟩ := hc
  obtain ⟨⟨H3, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.int_pow (v := I.fn .cosh (a + b * x)) (e := (k1 : 𝕜)) (r := I.fn .cosh (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (c + d * x)) (e := (k2 : 𝕜)) (r := I.fn .cosh (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H3, ⟨L.cosh_defined _, hp1.1⟩, L.cosh_defined _, hp2.1⟩, ?_⟩
  ring

theorem rule87_v2fractional_real : CRule.HoldsFX rule87.heads rule87 .real :=
  ⟨by simp [Supported, rule87.heads], fun E _ => rule87_linear (Laws.realWith E)⟩

theorem rule87_v2fractional_complex : CRule.HoldsFX rule87.heads rule87 .complex :=
  ⟨by simp [Supported, rule87.heads], fun E _ => rule87_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S6_7_9
