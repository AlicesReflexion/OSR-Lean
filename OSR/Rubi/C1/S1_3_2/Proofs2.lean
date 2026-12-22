module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_3_2.Stated2
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_3_2

end OSR.Rubi.S1_3_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.3.2 #2, with e (b^2 - 4 a c) a^(-1) + 8 a d e b^(-1) ≥ 0. -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_1_3_2_u_r2_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203078
  description := "RUBI 1.3.2 #2"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#2"

/-- The heads `rule2_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule2_nondegenerate.heads : List OSR.HeadSem := rule2.heads

theorem rule2_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, ⟨H6, H7⟩, Hg1⟩ := hc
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
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp; ring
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
  refine ⟨⟨⟨H8, ⟨H4, ⟨⟨H1, H2⟩, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp3.1⟩,
      ⟨H4, ⟨⟨H1, H2⟩, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp4.1⟩, hp2.1, ?_⟩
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

theorem rule2_nondegenerate_v2fractional_real : CRule.HoldsFX rule2_nondegenerate.heads rule2_nondegenerate .real :=
  ⟨by simp [Supported, rule2_nondegenerate.heads, rule2.heads, Heads.polyQ],
      fun E _ => rule2_nondegenerate_linear (Laws.realWith E)⟩

theorem rule2_nondegenerate_v2fractional_complex : CRule.HoldsFX rule2_nondegenerate.heads rule2_nondegenerate .complex :=
  ⟨by simp [Supported, rule2_nondegenerate.heads, rule2.heads, Heads.polyQ],
      fun E _ => rule2_nondegenerate_linear (Laws.complexWith E)⟩

/-- RUBI 1.3.2 #3, with d^2 + 8 a d e b^(-1) ≥ 0. -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_1_3_2_u_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203079
  description := "RUBI 1.3.2 #3"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#3"

/-- The heads `rule3_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule3_nondegenerate.heads : List OSR.HeadSem := rule3.heads

theorem rule3_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule3_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, Hg1⟩ := hc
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
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp; ring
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
  refine ⟨⟨⟨H6, ⟨H3, ⟨H2, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H4)⟩, hp3.1⟩, ⟨H3,
      ⟨H2, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H4)⟩, hp4.1⟩, hp2.1, ?_⟩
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

theorem rule3_nondegenerate_v2fractional_real : CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .real :=
  ⟨by simp [Supported, rule3_nondegenerate.heads, rule3.heads, Heads.polyQ],
      fun E _ => rule3_nondegenerate_linear (Laws.realWith E)⟩

theorem rule3_nondegenerate_v2fractional_complex : CRule.HoldsFX rule3_nondegenerate.heads rule3_nondegenerate .complex :=
  ⟨by simp [Supported, rule3_nondegenerate.heads, rule3.heads, Heads.polyQ],
      fun E _ => rule3_nondegenerate_linear (Laws.complexWith E)⟩

/-- RUBI 1.3.2 #6, with e (b^2 - 4 a c) a^(-1) + 8 a d e b^(-1) ≥ 0. -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_1_3_2_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["m", "a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203082
  description := "RUBI 1.3.2 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#6"

/-- The heads `rule6_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule6_nondegenerate.heads : List OSR.HeadSem := rule6.heads

theorem rule6_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, ⟨H7, H8⟩, Hg1⟩ := hc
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
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp; ring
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
  refine ⟨⟨⟨⟨H9, H10⟩, ⟨H5, ⟨⟨H2, H3⟩, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H6)⟩,
      hp3.1⟩, ⟨H5, ⟨⟨H2, H3⟩, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H6)⟩, hp4.1⟩,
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

theorem rule6_nondegenerate_v2fractional_real : CRule.HoldsFX rule6_nondegenerate.heads rule6_nondegenerate .real :=
  ⟨by simp [Supported, rule6_nondegenerate.heads, rule6.heads, Heads.polyQ],
      fun E _ => rule6_nondegenerate_linear (Laws.realWith E)⟩

theorem rule6_nondegenerate_v2fractional_complex : CRule.HoldsFX rule6_nondegenerate.heads rule6_nondegenerate .complex :=
  ⟨by simp [Supported, rule6_nondegenerate.heads, rule6.heads, Heads.polyQ],
      fun E _ => rule6_nondegenerate_linear (Laws.complexWith E)⟩

/-- RUBI 1.3.2 #7, with d^2 + 8 a d e b^(-1) ≥ 0. -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_3_2_u_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["m", "a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203083
  description := "RUBI 1.3.2 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#7"

/-- The heads `rule7_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule7_nondegenerate.heads : List OSR.HeadSem := rule7.heads

theorem rule7_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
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
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp; ring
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
  refine ⟨⟨⟨⟨H7, H8⟩, ⟨H4, ⟨H3, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp3.1⟩,
      ⟨H4, ⟨H3, (L.root_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp4.1⟩, hp2.1, ?_⟩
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

theorem rule7_nondegenerate_v2fractional_real : CRule.HoldsFX rule7_nondegenerate.heads rule7_nondegenerate .real :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.polyQ],
      fun E _ => rule7_nondegenerate_linear (Laws.realWith E)⟩

theorem rule7_nondegenerate_v2fractional_complex : CRule.HoldsFX rule7_nondegenerate.heads rule7_nondegenerate .complex :=
  ⟨by simp [Supported, rule7_nondegenerate.heads, rule7.heads, Heads.polyQ],
      fun E _ => rule7_nondegenerate_linear (Laws.complexWith E)⟩

theorem rule8_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule8.conditions rule8.body rule8.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule8, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8⟩ := hc
  have hn1 : -b ≠ 0 := fun h => H5 (by linear_combination -h)
  refine (eventually_ne_zero_linear (a) (b := -b) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule8_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions (away rule8.body rule8.excluded) rule8.result rule8.integrals := by
  refine L.linear_near rule8.excluded (by decide) fun env hc x hN => ?_
  simp only [rule8, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H9, H13⟩, Hx⟩ := hF
  have hn1 : a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
        * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
        * x ^ 4) * (1 / a ^ 3) by (field_simp), h, zero_mul])
  have hz1 : a ^ (-(3 * k1)) = ((a ^ k1) ^ 3)⁻¹ := zpow_shift (n := k1) H1 (-3) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4
      * (a ^ 3)⁻¹ * x ^ 4) (e := (k1 : 𝕜)) (r := (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2
      * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) ^ k1
      * ((a ^ k1) ^ 3)⁻¹) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
          * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
          * x ^ 4) * a ^ (-3 : ℤ) by (field_simp), mul_zpow, ← zpow_mul a,
          show (-3 : ℤ) * k1 = -(3 * k1) by ring, hz1])
  have hz2 : a ^ (3 * k1) = (a ^ k1) ^ 3 := zpow_shift (n := k1) H1 3 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := a) (e := 3 * (k1 : 𝕜)) (r := (a ^ k1) ^ 3) (3 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hn2 : -a + b * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : a ^ 5 + -1 * b ^ 5 * x ^ 5 ≠ 0 := by
    rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1) * (-a + b * x) * (a ^ 4 + a ^ 3 * b * x + a ^ 2
        * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn1)
  have hp3 := L.int_pow (v := a ^ 5 + -1 * b ^ 5 * x ^ 5) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1
      * (-a + b * x) ^ k1 * (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3
      * x ^ 3 + b ^ 4 * x ^ 4) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1 : 𝕜) * (-a + b * x) * (a ^ 4 + a ^ 3 * b
          * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring, mul_zpow,
          mul_zpow])
  have hp4 := L.int_pow (v := a + -1 * b * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-a + b
      * x) ^ k1) k1 (Hx)
      (by ring) (by
      rw [show a + -1 * b * x = (-1 : 𝕜) * (-a + b * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H9, hp3.1⟩, hp4.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (-a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4) ^ k1 = X1 at *
  generalize a ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize (-a + b * x) ^ k1 = X4 at *
  generalize I.ext.fn "Px" [x] = X5 at *
  field_simp

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ], fun E _ => ⟨rule8_isolated (NearLaws.realWith E),
      rule8_linear (NearLaws.realWith E)⟩⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads, Heads.polyQ],
      fun E _ => ⟨rule8_isolated (NearLaws.complexWith E), rule8_linear (NearLaws.complexWith E)⟩⟩

theorem rule9_isolated [CharZero 𝕜] (L : NearLaws I P) :
    ExcludedIsolatedF I P "x" rule9.conditions rule9.body rule9.excluded := by
  refine L.isolated fun env hc x hN => ?_
  simp only [rule9, Conds, CondVal, Dom, val, evalF, DefinedF, evalArgsF, DefinedArgsF, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : -b ≠ 0 := fun h => H6 (by linear_combination -h)
  refine (eventually_ne_zero_linear (a) (b := -b) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rule9_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions (away rule9.body rule9.excluded) rule9.result rule9.integrals := by
  refine L.linear_near rule9.excluded (by decide) fun env hc x hN => ?_
  simp only [rule9, Away, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8, H9⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H10, H11⟩, H15⟩, Hx⟩ := hF
  have hn1 : a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by
    rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
        * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
        * x ^ 4) * (1 / a ^ 3) by (field_simp), h, zero_mul])
  have hz1 : a ^ (-(3 * k1)) = ((a ^ k1) ^ 3)⁻¹ := zpow_shift (n := k1) H1 (-3) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.int_pow (v := a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4
      * (a ^ 3)⁻¹ * x ^ 4) (e := (k1 : 𝕜)) (r := (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2
      * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) ^ k1
      * ((a ^ k1) ^ 3)⁻¹) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
          * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
          * x ^ 4) * a ^ (-3 : ℤ) by (field_simp), mul_zpow, ← zpow_mul a,
          show (-3 : ℤ) * k1 = -(3 * k1) by ring, hz1])
  have hz2 : a ^ (3 * k1) = (a ^ k1) ^ 3 := zpow_shift (n := k1) H1 3 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := a) (e := 3 * (k1 : 𝕜)) (r := (a ^ k1) ^ 3) (3 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hn2 : -a + b * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : a ^ 5 + -1 * b ^ 5 * x ^ 5 ≠ 0 := by
    rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1) * (-a + b * x) * (a ^ 4 + a ^ 3 * b * x + a ^ 2
        * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn1)
  have hp3 := L.int_pow (v := a ^ 5 + -1 * b ^ 5 * x ^ 5) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1
      * (-a + b * x) ^ k1 * (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3
      * x ^ 3 + b ^ 4 * x ^ 4) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1 : 𝕜) * (-a + b * x) * (a ^ 4 + a ^ 3 * b
          * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring, mul_zpow,
          mul_zpow])
  have hp4 := L.int_pow (v := a + -1 * b * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-a + b
      * x) ^ k1) k1 (Hx)
      (by ring) (by
      rw [show a + -1 * b * x = (-1 : 𝕜) * (-a + b * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, hp4.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (-a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize P.pow x m = X1 at *
  generalize (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4) ^ k1 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize (-a + b * x) ^ k1 = X5 at *
  generalize I.ext.fn "Px" [x] = X6 at *
  field_simp

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ], fun E _ => ⟨rule9_isolated (NearLaws.realWith E),
      rule9_linear (NearLaws.realWith E)⟩⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ],
      fun E _ => ⟨rule9_isolated (NearLaws.complexWith E), rule9_linear (NearLaws.complexWith E)⟩⟩

end

end OSR.Rubi.S1_3_2
