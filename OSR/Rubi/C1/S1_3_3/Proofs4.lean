module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_3_3.Stated4
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_3

end OSR.Rubi.S1_3_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -, ⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hc
  obtain ⟨⟨hu, ⟨hR, hA⟩, h4⟩, ⟨-, hB⟩, h5⟩ := hF
  have h6 := L.pow.ne_zero _ _ h4
  have h7 := L.pow.ne_zero _ _ h5
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h6
  have h10 := right_ne_zero_of_mul h7
  have hr := (hP _ _).1 h1
  have ha := (hP _ _).1 h2
  have hb := (hP _ _).1 h3
  have q1 := quotient_mul_left hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "A" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "A" [v]⟩)
    hr ha (fun v => ⟨⟨(hr.choose_spec v).1, (ha.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  have q2 := quotient_mul_left hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "B" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "B" [v]⟩)
    hr hb (fun v => ⟨⟨(hr.choose_spec v).1, (hb.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  dsimp only [Heads.polynomialQuotient] at q1 q2
  rw [q1.2, q2.2]
  have p1 := L.int_pow (e := (k : 𝕜)) k h6 rfl rfl
  have p2 := L.int_pow (e := (j : 𝕜)) j h7 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h9 rfl rfl
  have p4 := L.int_pow (e := (j : 𝕜)) j h10 rfl rfl
  have p5 := L.int_pow (e := (k : 𝕜) + j) (k + j) h8 (by push_cast; rfl) rfl
  rw [p1.2, p2.2, p3.2, p4.2, p5.2, mul_zpow, mul_zpow, zpow_add₀ h8]
  refine ⟨?_, by ring⟩
  exact ⟨⟨⟨hu, hR, p5.1⟩, ⟨⟨⟨x, hR, hA⟩, s1⟩, q1.1⟩, p3.1⟩, ⟨⟨⟨x, hR, hB⟩, s1⟩, q2.1⟩, p4.1⟩

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.polynomialQuotient],
      fun E hE => rule6_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule6.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule6.heads]) _ rfl)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.polynomialQuotient],
      fun E hE => rule6_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule6.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule6.heads]) _ rfl)⟩

theorem rule7_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "q" = q at *
  obtain ⟨⟨j, rfl⟩, -, ⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hc
  obtain ⟨⟨hu, hR, hA⟩, ⟨-, hB⟩, h5⟩ := hF
  have h7 := L.pow.ne_zero _ _ h5
  obtain ⟨h8, h10⟩ := mul_ne_zero_iff.1 h7
  have hr := (hP _ _).1 h1
  have ha := (hP _ _).1 h2
  have hb := (hP _ _).1 h3
  have q1 := quotient_mul_left hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "A" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "A" [v]⟩)
    hr ha (fun v => ⟨⟨(hr.choose_spec v).1, (ha.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  have q2 := quotient_mul_left hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "B" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "B" [v]⟩)
    hr hb (fun v => ⟨⟨(hr.choose_spec v).1, (hb.choose_spec v).1⟩, rfl⟩) ⟨x, h8⟩ x
  dsimp only [Heads.polynomialQuotient] at q1 q2
  rw [q1.2, q2.2]
  have p2 := L.int_pow (e := (j : 𝕜)) j h7 rfl rfl
  have p4 := L.int_pow (e := (j : 𝕜)) j h10 rfl rfl
  have p5 := L.int_pow (e := (j : 𝕜) + 1) (j + 1) h8 (by push_cast; rfl) rfl
  rw [p2.2, p4.2, p5.2, mul_zpow, zpow_add_one₀ h8]
  refine ⟨?_, by ring⟩
  exact ⟨⟨⟨hu, hR, p5.1⟩, ⟨⟨x, hR, hA⟩, s1⟩, q1.1⟩, ⟨⟨⟨x, hR, hB⟩, s1⟩, q2.1⟩, p4.1⟩

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads, Heads.polyQ, Heads.polynomialQuotient],
      fun E hE => rule7_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule7.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule7.heads]) _ rfl)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.polyQ, Heads.polynomialQuotient],
      fun E hE => rule7_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule7.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule7.heads]) _ rfl)⟩

theorem rule13_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  exact hF

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real :=
  ⟨by simp [Supported, rule13.heads, Heads.polyQ, Heads.exponent],
      fun E _ => rule13_linear (NearLaws.realWith E)⟩

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.polyQ, Heads.exponent],
      fun E _ => rule13_linear (NearLaws.complexWith E)⟩

theorem rule15_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  exact hF

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.exponent],
      fun E _ => rule15_linear (NearLaws.realWith E)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.exponent],
      fun E _ => rule15_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_3_3
