module

public import OSR.Rubi.C1.S1_3_2.Stated4
public import OSR.Toolkit.DefinedCondition
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.2: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2_complexCoefficients.conditions rule2_complexCoefficients.body rule2_complexCoefficients.result rule2_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule2_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, ⟨H6, H7⟩, -⟩ := hc
  have Hr : I.rootDefined (e * (b ^ 2 + -1 * 4 * a * c) * a⁻¹ + 8 * a * d * e * b⁻¹) 2 := by tauto
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
        * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
        * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
      * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
          * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
          * d ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul d,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H5)
      (by ring) (rfl)
  have hq_1 : d * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b * e ^ 2 - 4 * c * d
      * e + d ^ 3 := by
    rw [L.root_sq _ Hr]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
        * e * x ^ 4) = 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
        * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2)
      * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
          * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = (2
          * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
          * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hp4 := L.int_pow (v := b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
      * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d
      * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c)
          * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
          * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
          * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
          * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H8, ⟨H4, ⟨⟨H1, H2⟩, Hr⟩, mul_ne_zero (by norm_num) (H5)⟩, hp3.1⟩,
      ⟨H4, ⟨⟨H1, H2⟩, Hr⟩, mul_ne_zero (by norm_num) (H5)⟩, hp4.1⟩, hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) = 1 * ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H5)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_split hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize d ^ k1 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X3 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X3) ^ k1 = X4 at *
  generalize (2 : 𝕜) ^ k1 = X5 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X3) ^ k1 = X6 at *
  generalize I.ext.fn "Px" [x] = X7 at *
  field_simp

theorem rule2_complexCoefficients_v2fractional_real : CRule.HoldsFX rule2_complexCoefficients.heads rule2_complexCoefficients .real :=
  ⟨by simp [Supported, rule2_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule2_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule2_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule2_complexCoefficients.heads rule2_complexCoefficients .complex :=
  ⟨by simp [Supported, rule2_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule2_complexCoefficients_linear (Laws.complexWith E)⟩

theorem rule3_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_complexCoefficients.conditions rule3_complexCoefficients.body rule3_complexCoefficients.result rule3_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule3_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, -⟩ := hc
  have Hr : I.rootDefined (d ^ 2 + 8 * a * d * e * b⁻¹) 2 := by tauto
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
        * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
          * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * d ^ (-2 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul d, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : d * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b
      * e ^ 2 + d ^ 3 := by
    rw [L.root_sq _ Hr]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 4 * d
        * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
        * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8
        * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
        * e)⁻¹ * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
  have hp4 := L.int_pow (v := b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H6, ⟨H3, ⟨H2, Hr⟩, mul_ne_zero (by norm_num) (H4)⟩, hp3.1⟩, ⟨H3,
      ⟨H2, Hr⟩, mul_ne_zero (by norm_num) (H4)⟩, hp4.1⟩, hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 1 * ((2
      * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2)
      * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 = (2 * b
      * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d
      * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_split hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  generalize d ^ k1 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X3 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X3) ^ k1 = X4 at *
  generalize (2 : 𝕜) ^ k1 = X5 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X3) ^ k1 = X6 at *
  generalize I.ext.fn "Px" [x] = X7 at *
  field_simp

theorem rule3_complexCoefficients_v2fractional_real : CRule.HoldsFX rule3_complexCoefficients.heads rule3_complexCoefficients .real :=
  ⟨by simp [Supported, rule3_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule3_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule3_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule3_complexCoefficients.heads rule3_complexCoefficients .complex :=
  ⟨by simp [Supported, rule3_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule3_complexCoefficients_linear (Laws.complexWith E)⟩

theorem rule6_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6_complexCoefficients.conditions rule6_complexCoefficients.body rule6_complexCoefficients.result rule6_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule6_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, ⟨H7, H8⟩, -⟩ := hc
  have Hr : I.rootDefined (e * (b ^ 2 + -1 * 4 * a * c) * a⁻¹ + 8 * a * d * e * b⁻¹) 2 := by tauto
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
        * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
        * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H5 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
      * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
          * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
          * d ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul d,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H6)
      (by ring) (rfl)
  have hq_1 : d * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b * e ^ 2 - 4 * c * d
      * e + d ^ 3 := by
    rw [L.root_sq _ Hr]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
        * e * x ^ 4) = 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
        * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2)
      * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
          * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = (2
          * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
          * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))
  have hp4 := L.int_pow (v := b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
      * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d
      * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c)
          * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
          * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
          * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
          * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H9, H10⟩, ⟨H5, ⟨⟨H2, H3⟩, Hr⟩, mul_ne_zero (by norm_num) (H6)⟩,
      hp3.1⟩, ⟨H5, ⟨⟨H2, H3⟩, Hr⟩, mul_ne_zero (by norm_num) (H6)⟩, hp4.1⟩,
      hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) = 1 * ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H6)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_split hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *
  generalize P.pow x m = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X1) ^ k1 = X5 at *
  generalize (2 : 𝕜) ^ k1 = X6 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X1) ^ k1 = X7 at *
  generalize I.ext.fn "Px" [x] = X8 at *
  field_simp

theorem rule6_complexCoefficients_v2fractional_real : CRule.HoldsFX rule6_complexCoefficients.heads rule6_complexCoefficients .real :=
  ⟨by simp [Supported, rule6_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule6_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule6_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule6_complexCoefficients.heads rule6_complexCoefficients .complex :=
  ⟨by simp [Supported, rule6_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule6_complexCoefficients_linear (Laws.complexWith E)⟩

theorem rule7_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7_complexCoefficients.conditions rule7_complexCoefficients.body rule7_complexCoefficients.result rule7_complexCoefficients.integrals := by
  refine L.linear_defined (by decide) fun env hc hv x hF => ?_
  simp only [rule7_complexCoefficients, Conds, CondVal, Values, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hv hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, -⟩ := hc
  have Hr : I.rootDefined (d ^ 2 + 8 * a * d * e * b⁻¹) 2 := by tauto
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
        * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
          * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * d ^ (-2 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul d, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H5)
      (by ring) (rfl)
  have hq_1 : d * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b
      * e ^ 2 + d ^ 3 := by
    rw [L.root_sq _ Hr]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 4 * d
        * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
        * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8
        * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
        * e)⁻¹ * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hp4 := L.int_pow (v := b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H7, H8⟩, ⟨H4, ⟨H3, Hr⟩, mul_ne_zero (by norm_num) (H5)⟩, hp3.1⟩,
      ⟨H4, ⟨H3, Hr⟩, mul_ne_zero (by norm_num) (H5)⟩, hp4.1⟩, hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 1 * ((2
      * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2)
      * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H5)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 = (2 * b
      * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d
      * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_split hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *
  generalize P.pow x m = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X1) ^ k1 = X5 at *
  generalize (2 : 𝕜) ^ k1 = X6 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X1) ^ k1 = X7 at *
  generalize I.ext.fn "Px" [x] = X8 at *
  field_simp

theorem rule7_complexCoefficients_v2fractional_real : CRule.HoldsFX rule7_complexCoefficients.heads rule7_complexCoefficients .real :=
  ⟨by simp [Supported, rule7_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule7_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule7_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule7_complexCoefficients.heads rule7_complexCoefficients .complex :=
  ⟨by simp [Supported, rule7_complexCoefficients.heads, Heads.polyQ],
    fun E _ => rule7_complexCoefficients_linear (Laws.complexWith E)⟩

end OSR.Rubi.S1_3_2
