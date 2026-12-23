module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_9.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_9

end OSR.Rubi.S1_2_1_9

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨-, hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = a * f / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain rfl : b = a * e / d := (eq_div_iff (H5)).2 (by linear_combination hq2)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (a * f / d * f⁻¹)) := by
    rcases Ho1 with h | ⟨-, hHo1⟩
    · exact Or.inl h
    refine Or.inr ?_
    · rw [show a * f / d * f⁻¹ = (a * f / d * f⁻¹) by (field_simp)]
      exact hHo1
  have hs_1 : a + a * e / d * x + a * f / d * x ^ 2 = (a * f / d * f⁻¹) * ((d + e * x + f
      * x ^ 2)) := by field_simp
  have hk1 := L.scale (a * f / d * f⁻¹) ((d + e * x + f * x ^ 2)) p hc_1 (by rw [← hs_1]; exact H10)
  have hp1 : P.powDefined (a + a * e / d * x + a * f / d * x ^ 2) p ∧ P.pow (a + a * e / d
      * x + a * f / d * x ^ 2) p = P.pow (a * f / d * f⁻¹) p * P.pow (d + e * x + f * x ^ 2) p :=
      ⟨H10, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.shift₂ (v := d + e * x + f * x ^ 2) (e := p + q) (r := P.pow (d + e * x + f
      * x ^ 2) p * P.pow (d + e * x + f * x ^ 2) q) 1 1 0 hk1.2.1 H11
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H9, hp2.1⟩, ⟨H7, hk1.1⟩, ?_⟩
  ring

theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_linear (NearLaws.realWith E)⟩

theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  ⟨by simp [Supported, rule1.heads, Heads.polyQ], fun E _ => rule1_linear (NearLaws.complexWith E)⟩

theorem rule3_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨-, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp3 := L.int_pow (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H8, hp3.1⟩, H10⟩, ⟨hp2.1, (zpow_ne_zero k1 H3)⟩, ?_⟩
  ring

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun E _ => rule3_linear (Laws.realWith E)⟩

theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨by simp [Supported, rule3.heads, Heads.polyQ], fun E _ => rule3_linear (Laws.complexWith E)⟩

theorem rule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f,
      env "q" = q at *
  obtain ⟨-, hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.int_pow (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp3 := L.int_pow (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H7, hp3.1⟩, H9⟩, ⟨hp2.1, (zpow_ne_zero k1 H3)⟩, ?_⟩
  ring

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ => rule4_linear (Laws.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads, Heads.polyQ], fun E _ => rule4_linear (Laws.complexWith E)⟩

theorem rule16_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, hK, -⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_two hC hf ((natDegree_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, true_and, and_true]
  rw [hv]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hD
  refine ⟨⟨hA, hB⟩, ⟨hK, hK⟩, ?_⟩
  generalize eK : c ^ 2 * d ^ 2 + -1 * b * c * d * e + a * c * e ^ 2 + b ^ 2 * d * f + -1 * 2 * a
      * c * d * f +
      -1 * a * b * e * f + a ^ 2 * f ^ 2 = K at *
  generalize eA : a + b * x + c * x ^ 2 = A at *
  generalize eB : d + e * x + f * x ^ 2 = B at *
  field_simp
  subst eK eA eB
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule16_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule16.heads]) _ rfl) (hE Heads.coefficient (by simp [rule16.heads]) _ rfl) (hE Heads.exponent (by simp [rule16.heads]) _ rfl)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule16_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule16.heads]) _ rfl) (hE Heads.coefficient (by simp [rule16.heads]) _ rfl) (hE Heads.exponent (by simp [rule16.heads]) _ rfl)⟩

theorem rule17_linear [CharZero 𝕜] (L : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, condF_pred,
    evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedSomewhere, evalArgsF,
    DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, -, hK, -⟩ := hc
  obtain ⟨-, hD⟩ := hF
  have hf := (hP _ _).1 h1
  have hv := eval_two hC hf ((natDegree_eq hX 2 (by rw [Nat.cast_ofNat]; exact h2)).trans_lt (by decide)) x
  obtain ⟨d0, d1, d2, -⟩ := coeff_defined hC hf
  dsimp only [Heads.coefficient] at hv d0 d1 d2
  simp only [s1, d0, d1, d2, true_and, and_true]
  rw [hv]
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at *
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at *
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hD
  refine ⟨⟨hA, hB⟩, ⟨hK, hK⟩, ?_⟩
  generalize eK : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -1 * 2 * a * c * d * f + a ^ 2 * f ^ 2 = K at *
  generalize eA : a + b * x + c * x ^ 2 = A at *
  generalize eB : d + f * x ^ 2 = B at *
  field_simp
  subst eK eA eB
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule17_linear (PolyLaws.realWith E) (hE Heads.polyQ (by simp [rule17.heads]) _ rfl) (hE Heads.coefficient (by simp [rule17.heads]) _ rfl) (hE Heads.exponent (by simp [rule17.heads]) _ rfl)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
      fun E hE => rule17_linear (PolyLaws.complexWith E) (hE Heads.polyQ (by simp [rule17.heads]) _ rfl) (hE Heads.coefficient (by simp [rule17.heads]) _ rfl) (hE Heads.exponent (by simp [rule17.heads]) _ rfl)⟩

end

end OSR.Rubi.S1_2_1_9
