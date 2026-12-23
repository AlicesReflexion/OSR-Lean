module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_1_4.Stated3
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_4

end OSR.Rubi.S1_2_1_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.2.1.4 #6, with b^2 - 4 a c ≥ 0. -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "b", "c", "p", "d", "e", "f", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "q"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201899
  description := "RUBI 1.2.1.4 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:6" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#6"

/-- The heads `rule9_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule9_nondegenerate.heads : List OSR.HeadSem := rule9.heads

theorem rule9_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9_nondegenerate.conditions rule9_nondegenerate.body rule9_nondegenerate.result rule9_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, Hg1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d + e * x + f * x ^ 2) (e := (k2 : 𝕜)) (r := (d + e * x + f
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) ((L.pow.ne_zero _ _ H6))
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x - I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp5 := L.int_pow (v := b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨⟨(L.root_of_nonneg _ Hg1), hp4.1⟩, (L.root_of_nonneg _ Hg1), hp5.1⟩, hp2.1⟩, ⟨hp3.1,
      (zpow_ne_zero k1 H2)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - I.root (b ^ 2 + -1 * 4
      * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H2)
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

theorem rule9_nondegenerate_v2fractional_real : CRule.HoldsFX rule9_nondegenerate.heads rule9_nondegenerate .real :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads],
      fun E _ => rule9_nondegenerate_linear (Laws.realWith E)⟩

theorem rule9_nondegenerate_v2fractional_complex : CRule.HoldsFX rule9_nondegenerate.heads rule9_nondegenerate .complex :=
  ⟨by simp [Supported, rule9_nondegenerate.heads, rule9.heads],
      fun E _ => rule9_nondegenerate_linear (Laws.complexWith E)⟩

/-- RUBI 1.2.1.4 #7, with b^2 - 4 a c ≥ 0. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "b", "c", "p", "d", "f", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "q"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201900
  description := "RUBI 1.2.1.4 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#7"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

theorem rule10_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule10_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f,
      env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, Hg1⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.int_pow (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := d + f * x ^ 2) (e := (k2 : 𝕜)) (r := (d + f
      * x ^ 2) ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H2)
      (by ring) (rfl)
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; ring
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) ((L.pow.ne_zero _ _ H5))
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hz1 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x - I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hp5 := L.int_pow (v := b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c
      * x) (e := (k1 : 𝕜)) (r := (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (b + 2 * c
          * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) by (generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *; field_simp; ring), mul_zpow, ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨⟨(L.root_of_nonneg _ Hg1), hp4.1⟩, (L.root_of_nonneg _ Hg1), hp5.1⟩, hp2.1⟩, ⟨hp3.1,
      (zpow_ne_zero k1 H2)⟩, ?_⟩
  have hq_2 : (4 * c) * (a + b * x + c * x ^ 2) = 1 * ((b + 2 * c * x - I.root (b ^ 2 + -1 * 4
      * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2)) := by
    linear_combination 1 * hq_1
  have hn6 : 4 * c ≠ 0 := by
    rw [show 4 * c = 4 * c by ring]
    exact mul_ne_zero (by norm_num) (H2)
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

theorem rule10_nondegenerate_v2fractional_real : CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .real :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads],
      fun E _ => rule10_nondegenerate_linear (Laws.realWith E)⟩

theorem rule10_nondegenerate_v2fractional_complex : CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .complex :=
  ⟨by simp [Supported, rule10_nondegenerate.heads, rule10.heads],
      fun E _ => rule10_nondegenerate_linear (Laws.complexWith E)⟩

/-- RUBI 1.2.1.4 #8, with -a c ≥ 0. -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_4_r8_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["a", "c", "p", "d", "e", "f", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "q"),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "q") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 201901
  description := "RUBI 1.2.1.4 #8"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q:8" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#8"

/-- The heads `rule11_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule11_nondegenerate.heads : List OSR.HeadSem := rule11.heads

theorem rule11_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f,
      env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -, -, hc0, -, -, -, hs⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.root_of_nonneg _ hs
  have h4 := L.root_sq _ h3
  have h5 := L.pow.ne_zero _ _ h1
  generalize I.root (-1 * a * c) 2 = s at *
  have e1 : (-1 * s + c * x) * (s + c * x) = c * (a + c * x ^ 2) := by linear_combination -h4
  have h6 := e1 ▸ mul_ne_zero hc0 h5
  obtain ⟨h7, h8⟩ := mul_ne_zero_iff.1 h6
  have p1 := L.int_pow (e := (k : 𝕜)) k h7 rfl rfl
  have p2 := L.int_pow (e := (k : 𝕜)) k h8 rfl rfl
  have p3 := L.int_pow (e := (k : 𝕜)) k hc0 rfl rfl
  have p4 := L.int_pow (e := (k : 𝕜)) k h5 rfl rfl
  have h9 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, ← mul_zpow, e1, mul_zpow]
  refine ⟨⟨⟨⟨h3, p1.1⟩, h3, p2.1⟩, h2⟩, ⟨p3.1, h9⟩, ?_⟩
  generalize c ^ k = C at *
  field_simp


theorem rule11_nondegenerate_v2fractional_real : CRule.HoldsFX rule11_nondegenerate.heads rule11_nondegenerate .real :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads],
      fun E _ => rule11_nondegenerate_linear (NearLaws.realWith E)⟩

theorem rule11_nondegenerate_v2fractional_complex : CRule.HoldsFX rule11_nondegenerate.heads rule11_nondegenerate .complex :=
  ⟨by simp [Supported, rule11_nondegenerate.heads, rule11.heads],
      fun E _ => rule11_nondegenerate_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_2_1_4
