module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_9.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_real : CRule.HoldsFX rule62.heads rule62 .real :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex :=
  ⟨by simp [Supported, rule62.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S6_7_9

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule59_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule59.conditions rule59.body rule59.result rule59.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule59, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .sinh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .sinh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.fn .sinh (I.ext.fn "w" [x])) (e := (k3 : 𝕜)) (r := I.fn .sinh (I.ext.fn "w" [x]) ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨⟨H2, L.sinh_defined _⟩, hp2.1⟩, ⟨H5, L.sinh_defined _⟩, hp3.1⟩, ?_⟩
  ring

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads], fun E _ => rule59_linear (Laws.realWith E)⟩

theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  ⟨by simp [Supported, rule59.heads], fun E _ => rule59_linear (Laws.complexWith E)⟩

theorem rule60_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule60.conditions rule60.body rule60.result rule60.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule60, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .cosh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.fn .cosh (I.ext.fn "w" [x])) (e := (k3 : 𝕜)) (r := I.fn .cosh (I.ext.fn "w" [x]) ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨⟨H2, L.cosh_defined _⟩, hp2.1⟩, ⟨H5, L.cosh_defined _⟩, hp3.1⟩, ?_⟩
  ring

theorem rule60_v2fractional_real : CRule.HoldsFX rule60.heads rule60 .real :=
  ⟨by simp [Supported, rule60.heads], fun E _ => rule60_linear (Laws.realWith E)⟩

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex :=
  ⟨by simp [Supported, rule60.heads], fun E _ => rule60_linear (Laws.complexWith E)⟩

theorem rule63_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule63.conditions rule63.body rule63.result rule63.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule63, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, ⟨k3, rfl⟩, Hg3⟩ := hc
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, ⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .sinh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .sinh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := I.fn .cosh (I.ext.fn "w" [x])) (e := (k3 : 𝕜)) (r := I.fn .cosh (I.ext.fn "w" [x]) ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp1.1, ⟨⟨H2, L.sinh_defined _⟩, hp2.1⟩, ⟨H5, L.cosh_defined _⟩, hp3.1⟩, ?_⟩
  ring

theorem rule63_v2fractional_real : CRule.HoldsFX rule63.heads rule63 .real :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_linear (Laws.realWith E)⟩

theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex :=
  ⟨by simp [Supported, rule63.heads], fun E _ => rule63_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S6_7_9
