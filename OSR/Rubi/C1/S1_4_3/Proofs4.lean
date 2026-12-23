module

public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_3.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_3

end OSR.Rubi.S1_4_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_4_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule56_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body rule56.result rule56.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule56, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨hm, hX⟩, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have h5 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 ≠ 0 := by
    by_cases hx : x = 0
    · subst hx
      simpa using hc0
    · by_cases h : 2 * c + -(d * x) = 0
      · have h8 : c = d * x * 2⁻¹ := by linear_combination 2⁻¹ * h
        have h9 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 = 3 * 4⁻¹ * (d * x) ^ 2 := by rw [h8]; ring
        rw [h9]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hd hx))
      · have h6 := (L.root_of_pos _ (L.one_add_pos _ (L.lt_mul _ _ (L.lt_ofNat 3)
          (L.lt_mul _ _ (L.mul_self_pos _ (mul_ne_zero hd hx))
            (L.lt_inv _ (L.mul_self_pos _ h)))))).2
        refine fun h9 => h6 ?_
        generalize eA : 2 * c + -(d * x) = A at *
        field_simp
        rw [← eA]
        linear_combination 4 * h9
  have e1 : c ^ 3 + d ^ 3 * x ^ 3 = (c + d * x) * (c ^ 2 + -1 * c * d * x + d ^ 2
      * x ^ 2) := by ring
  rw [e1]
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have h7 := zpow_ne_zero k h5
  rw [p1.2, p2.2, p3.2, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, ⟨hm, hX⟩, p2.1, h7⟩, ?_⟩
  generalize (c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2) ^ k = B at *
  field_simp

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨by simp [Supported, rule56.heads, Heads.polyQ, Heads.denominator],
      fun E _ => rule56_linear (LnLaws.realWith E)⟩

theorem rule57_linear [CharZero 𝕜] (L : LnLaws I P) :
    AntiderivRecHoldsF I P "x" rule57.conditions rule57.body rule57.result rule57.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule57, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "q" = q, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨hX, h2⟩, h3⟩ := hF
  have h4 := L.pow.ne_zero _ _ h2
  have h5 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 ≠ 0 := by
    by_cases hx : x = 0
    · subst hx
      simpa using hc0
    · by_cases h : 2 * c + -(d * x) = 0
      · have h8 : c = d * x * 2⁻¹ := by linear_combination 2⁻¹ * h
        have h9 : c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2 = 3 * 4⁻¹ * (d * x) ^ 2 := by rw [h8]; ring
        rw [h9]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hd hx))
      · have h6 := (L.root_of_pos _ (L.one_add_pos _ (L.lt_mul _ _ (L.lt_ofNat 3)
          (L.lt_mul _ _ (L.mul_self_pos _ (mul_ne_zero hd hx))
            (L.lt_inv _ (L.mul_self_pos _ h)))))).2
        refine fun h9 => h6 ?_
        generalize eA : 2 * c + -(d * x) = A at *
        field_simp
        rw [← eA]
        linear_combination 4 * h9
  have e1 : c ^ 3 + d ^ 3 * x ^ 3 = (c + d * x) * (c ^ 2 + -1 * c * d * x + d ^ 2
      * x ^ 2) := by ring
  rw [e1]
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero h4 h5) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have h7 := zpow_ne_zero k h5
  rw [p1.2, p2.2, p3.2, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, hX, p2.1, h7⟩, ?_⟩
  generalize (c ^ 2 + -1 * c * d * x + d ^ 2 * x ^ 2) ^ k = B at *
  field_simp

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads, Heads.polyQ, Heads.denominator],
      fun E _ => rule57_linear (LnLaws.realWith E)⟩

theorem rule58_isolated [CharZero 𝕜] (L : PolyLaws I P) :
    ExcludedIsolatedF I P "x" rule58.conditions rule58.body rule58.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule58, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, -, -, hd, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear c (b := -1 * d)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) x] with y hy using hy

theorem rule58_linear [CharZero 𝕜] (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule58.conditions
      (away rule58.body rule58.excluded) rule58.result rule58.integrals := by
  refine L.linear_near rule58.excluded (by decide) fun env hc x hN => ?_
  simp only [rule58, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨-, hq, ⟨k, rfl⟩, -, -, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨⟨hm, hX⟩, h2⟩, h3⟩, h4⟩ := hN.self_of_nhds
  have h5 := L.pow.ne_zero _ _ h2
  have e1 : c ^ 3 + -1 * d ^ 3 * x ^ 3 = c * ((c + -1 * d * x) * (c + d * x + e * x ^ 2)) := by
    linear_combination (c * x ^ 2 - d * x ^ 3) * hq
  rw [e1]
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero hc0 (mul_ne_zero h4 h5)) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k hc0 rfl rfl
  have h7 := zpow_ne_zero k h4
  have h8 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, mul_zpow, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, ⟨hm, hX⟩, p3.1, h7⟩, ⟨p4.1, h8⟩, ?_⟩
  generalize (c + -1 * d * x) ^ k = B at *
  generalize c ^ k = C at *
  field_simp

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads, Heads.polyQ, Heads.denominator], fun E _ =>
    ⟨rule58_isolated (PolyLaws.realWith E),
      rule58_linear (PolyLaws.realWith E)⟩⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads, Heads.polyQ, Heads.denominator], fun E _ =>
    ⟨rule58_isolated (PolyLaws.complexWith E),
      rule58_linear (PolyLaws.complexWith E)⟩⟩

theorem rule59_isolated [CharZero 𝕜] (L : PolyLaws I P) :
    ExcludedIsolatedF I P "x" rule59.conditions rule59.body rule59.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule59, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := hc
  filter_upwards [eventually_ne_zero_linear c (b := -1 * d)
    (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hd) x] with y hy using hy

theorem rule59_linear [CharZero 𝕜] (L : PolyLaws I P) :
    AntiderivRecHoldsF I P "x" rule59.conditions
      (away rule59.body rule59.excluded) rule59.result rule59.integrals := by
  refine L.linear_near rule59.excluded (by decide) fun env hc x hN => ?_
  simp only [rule59, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨-, hq, ⟨k, rfl⟩, -, -, -, hc0, hd, -⟩ := hc
  obtain ⟨⟨⟨hX, h2⟩, h3⟩, h4⟩ := hN.self_of_nhds
  have h5 := L.pow.ne_zero _ _ h2
  have e1 : c ^ 3 + -1 * d ^ 3 * x ^ 3 = c * ((c + -1 * d * x) * (c + d * x + e * x ^ 2)) := by
    linear_combination (c * x ^ 2 - d * x ^ 3) * hq
  rw [e1]
  have p1 := L.int_pow (e := (k : 𝕜)) k (mul_ne_zero hc0 (mul_ne_zero h4 h5)) rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k h4 rfl rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k hc0 rfl rfl
  have h7 := zpow_ne_zero k h4
  have h8 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, mul_zpow, mul_zpow]
  refine ⟨⟨⟨p1.1, h3⟩, hX, p3.1, h7⟩, ⟨p4.1, h8⟩, ?_⟩
  generalize (c + -1 * d * x) ^ k = B at *
  generalize c ^ k = C at *
  field_simp

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real :=
  ⟨by simp [Supported, rule59.heads, Heads.polyQ, Heads.denominator], fun E _ =>
    ⟨rule59_isolated (PolyLaws.realWith E),
      rule59_linear (PolyLaws.realWith E)⟩⟩

theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  ⟨by simp [Supported, rule59.heads, Heads.polyQ, Heads.denominator], fun E _ =>
    ⟨rule59_isolated (PolyLaws.complexWith E),
      rule59_linear (PolyLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S1_4_3
