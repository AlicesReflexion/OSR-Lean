module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨by simp [Supported, rule2.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_3_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule48_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨-, hq1, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2]
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(a2 * b1) / b2) ∧ I.lt 0 a2) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(a2 * b1) / b2 + b1 * P.pow x n) (a2 + b2 * P.pow x n) (-(a2
      * b1) / b2) a2 p hc_1 (by field_simp; ring)
  have hs_1 : -(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2 = (-(a2 * b1) / b2 + b1 * P.pow x n)
      * (a2 + b2 * P.pow x n) := by field_simp; ring
  have hp2 : P.powDefined (-(a2 * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p ∧ P.pow (-(a2
      * b1) / b2 * a2 + b1 * b2 * P.pow x n ^ 2) p = P.pow (-(a2 * b1) / b2 + b1 * P.pow x n) p
      * P.pow (a2 + b2 * P.pow x n) p := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H9, H11⟩, hj1.2 (hj1.1.2 ⟨H9, H11⟩)⟩
  simp only [hp2.2]
  refine ⟨⟨H7, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads, Heads.polyQ], fun E _ => rule48_linear (NearLaws.realWith E)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads, Heads.polyQ],
      fun E _ => rule48_linear (NearLaws.complexWith E)⟩

theorem rule3_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨-, h4⟩ := hF
  have r := quotient_mul_of_coeff hP hQ hC (g := ⟨fun v => v, fun _ => True⟩) h1 h2
    (fun _ => ⟨trivial, rfl⟩) x
  dsimp only [Heads.polynomialQuotient] at r
  refine ⟨⟨⟨⟨s1, x, trivial⟩, r.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * P.pow x n) p * r.2

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => rule3_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule3.heads]) _ rfl) (hE Heads.coefficient (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.coefficient],
      fun E hE => rule3_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule3.heads]) _ rfl) (hE Heads.coefficient (by simp [rule3.heads]) _ rfl)⟩

theorem rule4_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, -, ⟨-, h2⟩, -, -, hb, -⟩ := hc
  obtain ⟨hX, hx, hD⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have h4 := L.pow.ne_zero _ _ hx
  obtain ⟨K, hK, hn⟩ := L.pos_nat k hk hk0
  have e1 : I.toInt? n = some (K : ℤ) := toInt_nat I K hn
  have e2 := (L.int_pow (v := x) (e := n) K h4 (by rw [hn]; push_cast; rfl) (zpow_natCast x K)).2
  simp only [e1, zpow_natCast] at h2 ⊢
  rw [e2] at hD h3 ⊢
  have q := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun v => a + b * v ^ K, fun v => ∃ n, some (K : ℤ) = some n ∧ (n < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X ^ K, fun v => ⟨pow_dom K v, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨s1, x, pow_dom K x⟩, q.1⟩, hx, p1.1⟩, ?_⟩
  linear_combination P.pow (a + b * x ^ K) p * q.2

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.coefficient, Heads.exponent, Heads.identity],
      fun E hE => rule4_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule4.heads]) _ rfl) (hE Heads.identity (by simp [rule4.heads]) _ rfl)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.coefficient, Heads.exponent, Heads.identity],
      fun E hE => rule4_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule4.heads]) _ rfl) (hE Heads.identity (by simp [rule4.heads]) _ rfl)⟩

theorem rule24_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, ⟨⟨⟨-, -, -, h3⟩, -, -, h4⟩, hq⟩, ha, hb⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_two hC hf ((natDegree_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2
  simp only [s1, d0, d2, true_and, and_true]
  rw [hv]
  replace h3 := h3.resolve_left (Laws.not_int 1 3 (by decide) (by norm_num))
  replace h4 := h4.resolve_left (Laws.not_int 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 2 * 3⁻¹) 2 0 h3 rfl (by push_cast; ring) rfl
  have h5 := L.pow_root h3 3 (by norm_num)
  have h6 := L.pow_ne h3
  rw [p1.2, zpow_zero, mul_one] at hq
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [2] = c2 at *
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  replace hq : c0 + -1 * c1 * q + c2 * q ^ 2 = 0 := by rw [← hq]; norm_cast
  obtain rfl : a = b * q ^ 3 := by rw [h5]; field_simp
  have e1 : b * q ^ 3 + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  rw [e1] at hD ⊢
  have h7 := right_ne_zero_of_mul hD
  have h8 := right_ne_zero_of_mul h7
  have h9 := left_ne_zero_of_mul h7
  obtain rfl : c0 = c1 * q - c2 * q ^ 2 := by linear_combination hq
  refine ⟨⟨⟨hb, .inr h3⟩, ⟨⟨hb, .inr h3⟩, hb, .inr h3⟩, h8⟩, ⟨⟨hb, .inr h3⟩, ha⟩, ?_⟩
  generalize q ^ 2 + -1 * q * x + x ^ 2 = B at *
  field_simp
  ring

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule24_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule24.heads]) _ rfl) (hE Heads.coefficient (by simp [rule24.heads]) _ rfl) (hE Heads.exponent (by simp [rule24.heads]) _ rfl)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule24_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule24.heads]) _ rfl) (hE Heads.coefficient (by simp [rule24.heads]) _ rfl) (hE Heads.exponent (by simp [rule24.heads]) _ rfl)⟩

theorem rule25_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, ⟨⟨⟨-, -, -, h3⟩, -, -, h4⟩, hq⟩, ha, hb⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_two hC hf ((natDegree_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, true_and, and_true]
  rw [hv]
  replace h3 := h3.resolve_left (Laws.not_int 1 3 (by decide) (by norm_num))
  replace h4 := h4.resolve_left (Laws.not_int 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 2 * 3⁻¹) 2 0 h3 rfl (by push_cast; ring) rfl
  have h5 := L.pow_root h3 3 (by norm_num)
  have h6 := L.pow_ne h3
  rw [p1.2, zpow_zero, mul_one] at hq
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "P2" [v]] [2] = c2 at *
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  replace hq : c0 + c1 * q + c2 * q ^ 2 = 0 := by rw [← hq]; norm_cast
  obtain rfl : a = -b * q ^ 3 := by rw [h5]; field_simp
  have e1 : -b * q ^ 3 + b * x ^ 3 = b * ((x - q) * (q ^ 2 + q * x + x ^ 2)) := by ring
  rw [e1] at hD ⊢
  have h7 := right_ne_zero_of_mul hD
  have h8 := right_ne_zero_of_mul h7
  have h9 := left_ne_zero_of_mul h7
  obtain rfl : c0 = -(c1 * q) - c2 * q ^ 2 := by linear_combination hq
  refine ⟨⟨⟨⟨hb, .inr h3⟩, hb, .inr h3⟩, ⟨⟨hb, .inr h3⟩, hb, .inr h3⟩, h8⟩, ⟨⟨hb, .inr h3⟩, ha⟩, ?_⟩
  generalize q ^ 2 + q * x + x ^ 2 = B at *
  field_simp
  ring

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨by simp [Supported, rule25.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule25_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule25.heads]) _ rfl) (hE Heads.coefficient (by simp [rule25.heads]) _ rfl) (hE Heads.exponent (by simp [rule25.heads]) _ rfl)⟩

theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨by simp [Supported, rule25.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule25_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule25.heads]) _ rfl) (hE Heads.coefficient (by simp [rule25.heads]) _ rfl) (hE Heads.exponent (by simp [rule25.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_1_3_7
