module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem listRule7_v2fractional_real : CRule.HoldsFX listRule7.heads listRule7 .real :=
  ⟨by simp [Supported, listRule7.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule7_v2fractional_complex : CRule.HoldsFX listRule7.heads listRule7 .complex :=
  ⟨by simp [Supported, listRule7.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule8_v2fractional_real : CRule.HoldsFX listRule8.heads listRule8 .real :=
  ⟨by simp [Supported, listRule8.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  ⟨by simp [Supported, listRule8.heads, Heads.polyQ], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S1_2_2_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule17_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule17.conditions listRule17.body listRule17.result listRule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, ⟨k2, rfl⟩, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H12 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.half_pow (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H12
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.int_pow (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H12))⟩, ⟨H10, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H12))
  have hx2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k2 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X3 at *
  generalize I.ext.fn "Px" [x ^ 2] = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule17_v2fractional_real : CRule.HoldsFX listRule17.heads listRule17 .real :=
  ⟨by simp [Supported, listRule17.heads, Heads.polyQ],
      fun E _ => listRule17_linear (Laws.realWith E)⟩

theorem listRule17_v2fractional_complex : CRule.HoldsFX listRule17.heads listRule17 .complex :=
  ⟨by simp [Supported, listRule17.heads, Heads.polyQ],
      fun E _ => listRule17_linear (Laws.complexWith E)⟩

theorem listRule18_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule18.conditions listRule18.body listRule18.result listRule18.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, hi1⟩, ⟨k2, rfl⟩, -, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k1 H10 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp2 := L.half_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hp3 := L.int_pow (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨H8, hp1.1⟩, hp3.1⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H10))
  have hx2 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hs1 := L.root_sq _ hr1
  generalize (d + e * x ^ 2) ^ k2 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  generalize (a + c * x ^ 4) ^ k1 = X3 at *
  generalize I.ext.fn "Px" [x ^ 2] = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  field_simp
  subst eD1
  ring

theorem listRule18_v2fractional_real : CRule.HoldsFX listRule18.heads listRule18 .real :=
  ⟨by simp [Supported, listRule18.heads, Heads.polyQ],
      fun E _ => listRule18_linear (Laws.realWith E)⟩

theorem listRule18_v2fractional_complex : CRule.HoldsFX listRule18.heads listRule18 .complex :=
  ⟨by simp [Supported, listRule18.heads, Heads.polyQ],
      fun E _ => listRule18_linear (Laws.complexWith E)⟩

theorem rule33_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule33.conditions rule33.body rule33.result rule33.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule33, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨⟨-, hm⟩, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.toPoly fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] [] + 1) * P.pow 2 (-1))
    (N * 2⁻¹ + 1) ((N + 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, hm⟩, h3⟩, h4⟩, ⟨⟨⟨⟨hE, h2⟩, r1⟩, p1.1⟩, h3⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c
      * x ^ 4) p +
      1 * f⁻¹ * (T * P.pow (f * x) (m + 1) * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c
          * x ^ 4) p) =
      Y * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (f * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule33_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule33.heads]) _ rfl) (hE Heads.coefficient (by simp [rule33.heads]) _ rfl) (hE Heads.exponent (by simp [rule33.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule33.heads]) _ rfl)⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule33_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule33.heads]) _ rfl) (hE Heads.coefficient (by simp [rule33.heads]) _ rfl) (hE Heads.exponent (by simp [rule33.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule33.heads]) _ rfl)⟩

theorem rule34_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule34, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hd, -, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨⟨-, hm⟩, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.toPoly fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1) + 1) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] [] + 1) * P.pow 2 (-1))
    (N * 2⁻¹ + 1) ((N + 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  have p1 := L.shift (e := m + 1) 1 1 hm rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, hm⟩, h3⟩, h4⟩, ⟨⟨⟨⟨hE, h2⟩, r1⟩, p1.1⟩, h3⟩, h4⟩, hd, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p +
      1 * f⁻¹ * (T * P.pow (f * x) (m + 1) * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p) =
      Y * P.pow (f * x) m * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p := by
    intro S T Y h
    rw [h, p1.2, zpow_one, zpow_one]
    generalize P.pow (f * x) m = X
    field_simp
  exact key _ _ _ r2

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule34_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule34.heads]) _ rfl) (hE Heads.coefficient (by simp [rule34.heads]) _ rfl) (hE Heads.exponent (by simp [rule34.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule34.heads]) _ rfl)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule34_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule34.heads]) _ rfl) (hE Heads.coefficient (by simp [rule34.heads]) _ rfl) (hE Heads.exponent (by simp [rule34.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule34.heads]) _ rfl)⟩

theorem rule47_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.toPoly fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h3⟩, h4⟩, ⟨⟨⟨hE, h2⟩, r1⟩, h3⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p + x * T
      * P.pow (d + e * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p = Y * P.pow (d + e
      * x ^ 2) q * P.pow (a + b * x ^ 2 + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule47_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule47.heads]) _ rfl) (hE Heads.coefficient (by simp [rule47.heads]) _ rfl) (hE Heads.exponent (by simp [rule47.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule47.heads]) _ rfl)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule47_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule47.heads]) _ rfl) (hE Heads.coefficient (by simp [rule47.heads]) _ rfl) (hE Heads.exponent (by simp [rule47.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule47.heads]) _ rfl)⟩

theorem rule48_linear [CharZero 𝕜] (L : NearLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning)
    (hS : I.ext.Gives Heads.finiteSum.sym Heads.finiteSumMeaning) :
    AntiderivRecHoldsF I P "x" rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule48, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, toInt?_neg_one,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, -, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨-, h3⟩, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := expon_eq hX ⟨fun v => I.ext.fn "Pr" [v], fun v => I.ext.fnDefined "Pr" [v]⟩
  dsimp only at hN
  have hi := (L.int_pow (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  generalize hn : (Heads.toPoly fun v => I.ext.fn "Pr" [v]).natDegree = N at hN
  have h2 : (∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined (2 : 𝕜) (-1) :=
    .inl ⟨-1, rfl, fun _ => trivial⟩
  obtain ⟨r0, r1, r2⟩ := coeffSum_even_odd hC hS hf x
    (b₀ := I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] []
        * P.pow 2 (-1)) (b₁ := (I.ext.bind Heads.exponent.sym [fun v => I.ext.fn "Pr" [v]] [] + -1 * 1) * P.pow 2 (-1))
    (N * 2⁻¹) ((N + -1 * 1) * 2⁻¹) (by rw [hN, hi]; push_cast; ring)
    (by rw [hN, hi]; push_cast; ring)
    (by rw [hn]; linarith) (by rw [hn]; linarith)
  refine ⟨⟨⟨⟨⟨⟨hE, h2⟩, r0⟩, h3⟩, h4⟩, ⟨⟨⟨hE, h2⟩, r1⟩, h3⟩, h4⟩, ?_⟩
  have key : ∀ S T Y : 𝕜,
      Y = S + x * T → S * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p + x * T
      * P.pow (d + e * x ^ 2) q * P.pow (a + c * x ^ 4) p = Y * P.pow (d + e * x ^ 2) q
      * P.pow (a + c * x ^ 4) p := by
    intro S T Y h
    rw [h]
    ring
  exact key _ _ _ r2

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule48_linear (NearLaws.realWith E) (hE Heads.polyQ (by simp [rule48.heads]) _ rfl) (hE Heads.coefficient (by simp [rule48.heads]) _ rfl) (hE Heads.exponent (by simp [rule48.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule48.heads]) _ rfl)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads, Heads.polyQ, Heads.coefficient, Heads.exponent,
      Heads.finiteSum], fun E hE => rule48_linear (NearLaws.complexWith E) (hE Heads.polyQ (by simp [rule48.heads]) _ rfl) (hE Heads.coefficient (by simp [rule48.heads]) _ rfl) (hE Heads.exponent (by simp [rule48.heads]) _ rfl) (hE Heads.finiteSum (by simp [rule48.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_2_7
