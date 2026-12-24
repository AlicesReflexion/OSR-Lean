module

public import OSR.Rubi.C1.S1_2_1_1.Stated6
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7_complexCoefficients.conditions rule7_complexCoefficients.body rule7_complexCoefficients.result rule7_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule7_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, -⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) * (b
      * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) ≠ 0 := by
    rw [show (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) * (b
        * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) = (1 / 4) * (b + 2 * c
        * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a
        * c) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨Hr, Hr⟩, hn4⟩, ?_⟩
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hs1 := L.root_sq _ Hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule7_complexCoefficients_v2fractional_real : CRule.HoldsFX rule7_complexCoefficients.heads rule7_complexCoefficients .real :=
  ⟨by simp [Supported, rule7_complexCoefficients.heads],
    fun E _ => rule7_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule7_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule7_complexCoefficients.heads rule7_complexCoefficients .complex :=
  ⟨by simp [Supported, rule7_complexCoefficients.heads],
    fun E _ => rule7_complexCoefficients_linear (Laws.complexWith E)⟩

theorem rule12_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12_complexCoefficients.conditions rule12_complexCoefficients.body rule12_complexCoefficients.result rule12_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule12_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, -⟩ := hc
  have Hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H3)
      (by ring) (rfl)
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ Hr]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) ((L.pow.ne_zero _ _ hF))
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x - I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp4 := L.int_pow (v := b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Hr, hp3.1⟩, Hr, hp4.1⟩, ⟨hp2.1,
      (zpow_ne_zero k1 H3)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - I.root (b ^ 2 + -1 * 4
      * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H3)
  have hz3 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * c) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * c ^ k1 := by
    rw [show 4 * c = (2 : 𝕜) ^ (2 : ℤ) * c by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz3]
  have hz2 : (a + b * x + c * x ^ 2) ^ k1 = (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ^ k1 * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1 * 1
      * (((2 : 𝕜) ^ k1) ^ 2 * c ^ k1)⁻¹ := by
    rw [zpow_split hq_2 hn6, hb1, one_zpow]
  rw [hz2]
  ring

theorem rule12_complexCoefficients_v2fractional_real : CRule.HoldsFX rule12_complexCoefficients.heads rule12_complexCoefficients .real :=
  ⟨by simp [Supported, rule12_complexCoefficients.heads],
    fun E _ => rule12_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule12_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule12_complexCoefficients.heads rule12_complexCoefficients .complex :=
  ⟨by simp [Supported, rule12_complexCoefficients.heads],
    fun E _ => rule12_complexCoefficients_linear (Laws.complexWith E)⟩

theorem listRule15_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule15_complexCoefficients.conditions listRule15_complexCoefficients.body listRule15_complexCoefficients.result listRule15_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule15_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H2, H3, H4, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ Hr]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) ((L.pow.ne_zero _ _ hF))
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x - I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp4 := L.int_pow (v := b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Hr, hp3.1⟩, Hr, hp4.1⟩, ⟨hp2.1,
      (zpow_ne_zero k1 H4)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - I.root (b ^ 2 + -1 * 4
      * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hz3 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * c) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * c ^ k1 := by
    rw [show 4 * c = (2 : 𝕜) ^ (2 : ℤ) * c by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz3]
  have hz2 : (a + b * x + c * x ^ 2) ^ k1 = (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ^ k1 * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1 * 1
      * (((2 : 𝕜) ^ k1) ^ 2 * c ^ k1)⁻¹ := by
    rw [zpow_split hq_2 hn6, hb1, one_zpow]
  rw [hz2]
  ring

theorem listRule15_complexCoefficients_v2fractional_real : CRule.HoldsFX listRule15_complexCoefficients.heads listRule15_complexCoefficients .real :=
  ⟨by simp [Supported, listRule15_complexCoefficients.heads],
    fun E _ => listRule15_complexCoefficients_linear (Laws.realWith E)⟩

theorem listRule15_complexCoefficients_v2fractional_complex : CRule.HoldsFX listRule15_complexCoefficients.heads listRule15_complexCoefficients .complex :=
  ⟨by simp [Supported, listRule15_complexCoefficients.heads],
    fun E _ => listRule15_complexCoefficients_linear (Laws.complexWith E)⟩

end OSR.Rubi.S1_2_1_1
