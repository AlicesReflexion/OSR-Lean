module

public import OSR.Rubi.C1.S1_1_2_7.Stated6
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs of the rules with wider conditions -/

namespace OSR.Rubi.S1_1_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_complexCoefficients_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_complexCoefficients.conditions rule27_complexCoefficients.body rule27_complexCoefficients.result rule27_complexCoefficients.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_complexCoefficients, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, ⟨H6, Hr⟩, -⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := a + b * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : a * I.root (-1 * b * a⁻¹) 2 ^ 2 = -b := by
    rw [L.root_sq _ Hr]; field_simp
  have hn1 : x * I.root (-1 * b * a⁻¹) 2 - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    linear_combination -(a * (x * I.root (-1 * b * a⁻¹) 2 + 1)) * h + x ^ 2 * hq_1)
  have hn2 : 1 + -1 * I.root (-1 * b * a⁻¹) 2 * x ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hp4 := L.int_pow (v := 1 + -1 * I.root (-1 * b * a⁻¹) 2
      * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (x * I.root (-1 * b * a⁻¹) 2 - 1) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show 1 + -1 * I.root (-1 * b * a⁻¹) 2 * x = (-1 : 𝕜) * (x * I.root (-1 * b
          * a⁻¹) 2 - 1) by ring, mul_zpow])
  have hn3 : x * I.root (-1 * b * a⁻¹) 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    linear_combination -(a * (x * I.root (-1 * b * a⁻¹) 2 - 1)) * h + x ^ 2 * hq_1)
  have hn4 : 1 + I.root (-1 * b * a⁻¹) 2 * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hp5 := L.int_pow (v := 1 + I.root (-1 * b * a⁻¹) 2 * x) (e := (k1 : 𝕜)) (r := (x
      * I.root (-1 * b * a⁻¹) 2 + 1) ^ k1) k1 (hn4)
      (by ring) (by
      rw [show 1 + I.root (-1 * b * a⁻¹) 2 * x = (x * I.root (-1 * b * a⁻¹) 2 + 1) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨hp1.1, ⟨H4, Hr⟩, hp4.1⟩, ⟨H4, Hr⟩, hp5.1⟩,
      hp3.1, ?_⟩
  have hq_2 : -1 * (a + b * x ^ 2) = a * ((x * I.root (-1 * b * a⁻¹) 2 - 1) * (x * I.root (-1 * b
      * a⁻¹) 2 + 1)) := by
    linear_combination -x ^ 2 * hq_1
  have hb1 : (-1) ^ k1 = (-1 : 𝕜) ^ k1 := by
    rw [show -1 = (-1 : 𝕜) by ring, ]
  have hb2 : (a) ^ k1 = a ^ k1 := by
    rw [show a = a by ring, ]
  have hz1 : (a + b * x ^ 2) ^ k1 = (x * I.root (-1 * b * a⁻¹) 2 - 1) ^ k1 * (x * I.root (-1 * b
      * a⁻¹) 2 + 1) ^ k1 * a ^ k1 * ((-1 : 𝕜) ^ k1)⁻¹ := by
    rw [zpow_split hq_2 (by norm_num), hb1, hb2]
  rw [hz1]
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    generalize (c + d * x) ^ k2 = X1 at *
    generalize a ^ k1 = X2 at *
    generalize I.root (-1 * b * a⁻¹) 2 = X3 at *
    generalize (x * X3 - 1) ^ k1 = X5 at *
    generalize (x * X3 + 1) ^ k1 = X6 at *
    field_simp
  · rw [hsg]
    have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    generalize (c + d * x) ^ k2 = X1 at *
    generalize a ^ k1 = X2 at *
    generalize I.root (-1 * b * a⁻¹) 2 = X3 at *
    generalize (x * X3 - 1) ^ k1 = X5 at *
    generalize (x * X3 + 1) ^ k1 = X6 at *
    field_simp

theorem rule27_complexCoefficients_v2fractional_real : CRule.HoldsFX rule27_complexCoefficients.heads rule27_complexCoefficients .real :=
  ⟨by simp [Supported, rule27_complexCoefficients.heads],
    fun E _ => rule27_complexCoefficients_linear (Laws.realWith E)⟩

theorem rule27_complexCoefficients_v2fractional_complex : CRule.HoldsFX rule27_complexCoefficients.heads rule27_complexCoefficients .complex :=
  ⟨by simp [Supported, rule27_complexCoefficients.heads],
    fun E _ => rule27_complexCoefficients_linear (Laws.complexWith E)⟩

end OSR.Rubi.S1_1_2_7
