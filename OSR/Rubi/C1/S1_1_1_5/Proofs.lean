module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_5.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule5_v2fractional_real : CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨by simp [Supported, rule5.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule5_v2fractional_real : CRule.HoldsFX listRule5.heads listRule5 .real :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ, Heads.exponent], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  ⟨by simp [Supported, listRule5.heads, Heads.polyQ, Heads.exponent], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_1_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_1_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, -, H1, H2, H3⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H5 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.half_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H5
      (by push_cast; ring) (by rw [hb1])
  have hp2 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨H4, hp2.1⟩, H6⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H5))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ hr1
  generalize I.root (c + d * x) 2 = X1 at *
  generalize (c + d * x) ^ k1 = X2 at *
  generalize I.ext.fn "Px" [x] = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X1 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ => rule4_linear (Laws.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ => rule4_linear (Laws.complexWith E)⟩

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨-, hq1, rfl, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (-(b * c) / d) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · exact hHo1
    · exact hHo2
  have hj1 := L.conj (-(b * c) / d + b * x) (c + d * x) (-(b
      * c) / d) c m hc_1 (by field_simp; ring)
  have hs_1 : -(b * c) / d * c + b * d * x ^ 2 = (-(b * c) / d + b * x) * (c + d
      * x) := by field_simp; ring
  have hp1 : P.powDefined (-(b * c) / d * c + b * d * x ^ 2) m ∧ P.pow (-(b * c) / d * c + b * d
      * x ^ 2) m = P.pow (-(b * c) / d + b * x) m * P.pow (c + d * x) m := by
    rw [hs_1]
    exact ⟨hj1.1.2 ⟨H6, H7⟩, hj1.2 (hj1.1.2 ⟨H6, H7⟩)⟩
  simp only [hp1.2]
  refine ⟨⟨H5, hp1.1⟩, ?_⟩
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_linear (NearLaws.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_linear (NearLaws.complexWith E)⟩

theorem rule3_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨-, hD⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a + b * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨⟨s1, x, trivial⟩, q.1⟩, p1.1⟩, h4⟩, ?_⟩
  linear_combination P.pow (a + b * x) m * P.pow (c + d * x) n * q.2

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule3_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule3.heads]) _ rfl) (hE Heads.identity (by simp [rule3.heads]) _ rfl)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule3_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule3.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule3.heads]) _ rfl) (hE Heads.identity (by simp [rule3.heads]) _ rfl)⟩

theorem listRule4_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" listRule4.conditions listRule4.body listRule4.result listRule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨⟨hX, h1⟩, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.root_of_half _ _ k h1 (by rw [← hk]; ring)
  have h5 := L.root_ne h4 h3
  have p1 := L.half_pow (e := n) (k - 1) h1 (by push_cast; linear_combination hk) rfl
  have p2 := L.int_pow (e := n + 1 * 2⁻¹) k h3 hk rfl
  refine ⟨⟨⟨h4, h5⟩, ⟨hX, p2.1⟩, h2⟩, ?_⟩
  rw [p1.2, p2.2, zpow_sub_one₀ h3]
  have h6 := L.root_sq _ h4
  generalize (c + d * x) ^ k = U
  generalize I.root (c + d * x) 2 = r at *
  generalize c + d * x = B at *
  subst h6
  field_simp

theorem listRule4_v2fractional_real : CRule.HoldsFX listRule4.heads listRule4 .real :=
  ⟨by simp [Supported, listRule4.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E _ => listRule4_linear (NearLaws.realWith E)⟩

theorem listRule4_v2fractional_complex : CRule.HoldsFX listRule4.heads listRule4 .complex :=
  ⟨by simp [Supported, listRule4.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E _ => listRule4_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_1_5
