module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_2_7.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule47_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.reduction (derivative% rule47) rfl (by decide) fun env hc x hF => ?_
  simp only [rule47, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1 * 2) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H9⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ =>
    rule47_reduction (Laws.realWith E)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun E _ =>
    rule47_reduction (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_7

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_2_7

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.1.2.7 #36, with -b a^(-1) ≥ 0. -/
def rule27_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_7_r36_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.var "p"))))]
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 200661
  description := "RUBI 1.1.2.7 #36"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:36" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#36"

/-- The heads `rule27_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule27_nondegenerate.heads : List OSR.HeadSem := rule27.heads

theorem rule27_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule27_nondegenerate.conditions rule27_nondegenerate.body rule27_nondegenerate.result rule27_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, -, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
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
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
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
  refine ⟨⟨⟨hp1.1, ⟨H4, (L.root_of_nonneg _ Hg1)⟩, hp4.1⟩, ⟨H4, (L.root_of_nonneg _ Hg1)⟩, hp5.1⟩,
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

theorem rule27_nondegenerate_v2fractional_real : CRule.HoldsFX rule27_nondegenerate.heads rule27_nondegenerate .real :=
  ⟨by simp [Supported, rule27_nondegenerate.heads, rule27.heads],
      fun E _ => rule27_nondegenerate_linear (Laws.realWith E)⟩

theorem rule27_nondegenerate_v2fractional_complex : CRule.HoldsFX rule27_nondegenerate.heads rule27_nondegenerate .complex :=
  ⟨by simp [Supported, rule27_nondegenerate.heads, rule27.heads],
      fun E _ => rule27_nondegenerate_linear (Laws.complexWith E)⟩

end

end OSR.Rubi.S1_1_2_7
