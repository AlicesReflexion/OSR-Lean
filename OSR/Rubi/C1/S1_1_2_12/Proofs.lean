module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_12.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_12

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_1_2_12

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_12

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule8_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨-, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := (k1 : 𝕜)) (r := c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
          * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hb1 : (d + e * x) ^ k1 = (d + e * x) ^ k1 := rfl
  have hp2 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜)) (r := P.pow (d + e * x) m * (d + e
      * x) ^ k1) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x ≠ 0 := by
    rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = (c * (-d + e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H5) (hn2)) (pow_ne_zero _ H2)
  have hp3 := L.int_pow (v := -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹
      * x) (e := (k1 : 𝕜)) (r := c ^ k1 * (-d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x = c * (-d + e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, H8⟩, ?_⟩
  ring

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => rule8_linear (Laws.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => rule8_linear (Laws.complexWith E)⟩

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -⟩ := hc
  obtain ⟨⟨hD, -⟩, h4⟩ := hF
  have h3 := L.pow.ne_zero _ _ hD
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => d + e * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C d + .C e * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, h4⟩, ?_⟩
  linear_combination P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p * q.2

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule1_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule1.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule1.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule1.heads]) _ rfl) (hE Heads.identity (by simp [rule1.heads]) _ rfl)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule1_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule1.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule1.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule1.heads]) _ rfl) (hE Heads.identity (by simp [rule1.heads]) _ rfl)⟩

theorem rule4_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hQ : I.ext.Gives Heads.polynomialQuotient.sym Heads.quotientMeaning)
    (hR : I.ext.Gives Heads.polynomialRemainder.sym Heads.remainderMeaning)
    (hI : I.ext.Gives Heads.identity.sym Heads.identityMeaning) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hq, ⟨-, h2⟩, hd, he, -⟩ := hc
  obtain ⟨⟨hA, -⟩, hT⟩ := hF
  have h3 := L.pow.ne_zero _ _ hA
  have h4 := L.pow.ne_zero _ _ hT
  have h5 : (d + e * x) * (a * e + c * d * x) = d * e * (a + c
      * x ^ 2) := by linear_combination x * hq
  have h6 : a * e + c * d * x ≠ 0 := right_ne_zero_of_mul (h5 ▸ mul_ne_zero (mul_ne_zero hd he) h4)
  have h7 : d * e * ((d + e * x)⁻¹ * (a + c * x ^ 2)) = a * e + c * d * x := by
    rw [← mul_assoc, mul_comm (d * e), mul_assoc, ← h5, inv_mul_cancel_left₀ h3]
  have q := poly_quotient_mul hP hQ hR hI (g := ⟨fun v => a * e + c * d * v, fun v => True⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C (a * e) + .C (c * d) * .X, fun v => ⟨trivial, by simp⟩⟩ ⟨x,
        h6⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := m + -1 * 1) 1 (-1) hA rfl (by push_cast; ring) rfl
  have p2 := L.shift (e := p + 1) 1 1 hT rfl (by push_cast; ring) rfl
  rw [p1.2, p2.2, zpow_one, zpow_one, zpow_one, zpow_neg_one]
  refine ⟨⟨⟨p1.1, ⟨⟨s1, x, trivial⟩, q.1⟩⟩, p2.1⟩, ?_⟩
  linear_combination P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p * (q.2 + I.ext.bind _ _ _ * h7)

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule4_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule4.heads]) _ rfl) (hE Heads.identity (by simp [rule4.heads]) _ rfl)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identity],
      fun E hE => rule4_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rule4.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rule4.heads]) _ rfl) (hE Heads.identity (by simp [rule4.heads]) _ rfl)⟩

theorem rule6_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceLT, zpow_ofNat, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  exact ⟨⟨h3, h1, h2⟩, by ring⟩

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E _ => rule6_linear (NearLaws.realWith E)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E _ => rule6_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_12
