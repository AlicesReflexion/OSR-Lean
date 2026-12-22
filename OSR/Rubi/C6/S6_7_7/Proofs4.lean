module

public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C6.S6_7_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_7_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S6_7_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S6_7_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "m" = m, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, H1⟩ := hc
  obtain ⟨⟨⟨H2, H3⟩, ⟨H4, H5⟩, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := I.fn .sinh (I.ext.fn "v" [x])) (e := (k1 : 𝕜)) (r := I.fn .sinh (I.ext.fn "v" [x]) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := I.fn .cosh (I.ext.fn "v" [x])) (e := (k2 : 𝕜)) (r := I.fn .cosh (I.ext.fn "v" [x]) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H2, H3⟩, ⟨⟨H7, L.sinh_defined _⟩, hp1.1⟩, ⟨H7, L.cosh_defined _⟩, hp2.1⟩, ?_⟩
  ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_linear (Laws.realWith E)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S6_7_7
