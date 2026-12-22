module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C9.S9_3.Stated
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule68_fractional_real : rule68.HoldsF .real :=
  antiderivRecHoldsF_self (by decide)

theorem rule68_fractional_complex : rule68.HoldsF .complex :=
  antiderivRecHoldsF_self (by decide)

end

end OSR.Rubi.S9_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S9_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 9.4 #18, with -a b^(-1) ≥ 0. -/
def rule59_nondegenerate : CRule where
  id := "integration.rubi_9_4_r18_nondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "v") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "v")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "v") (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "v"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 208196
  description := "RUBI 9.4 #18"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:18" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#18"

theorem rule59_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule59_nondegenerate.conditions rule59_nondegenerate.body rule59_nondegenerate.result rule59_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule59_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "v" = v at *
  obtain ⟨H1, H2, H3, Hg1⟩ := hc
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
  have hn2 : v - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => hF (by
    linear_combination (b * (v + I.root (-1 * a * b⁻¹) 2)) * h + 1 * hq_1)
  have hx1 : I.root (-1 * a
      * b⁻¹) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2))))
  have hn3 : 1 + -1 * v * (I.root (-1 * a * b⁻¹) 2)⁻¹ ≠ 0 := by
    rw [show 1 + -1 * v * (I.root (-1 * a * b⁻¹) 2)⁻¹ = ((-1) * (v - I.root (-1 * a
        * b⁻¹) 2)) / (I.root (-1 * a
        * b⁻¹) 2) by (generalize I.root (-1 * a * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2)))))
  have hn5 : v + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => hF (by
    linear_combination (b * (v - I.root (-1 * a * b⁻¹) 2)) * h + 1 * hq_1)
  have hn6 : 1 + v * (I.root (-1 * a * b⁻¹) 2)⁻¹ ≠ 0 := by
    rw [show 1 + v * (I.root (-1 * a * b⁻¹) 2)⁻¹ = ((v + I.root (-1 * a * b⁻¹) 2)) / (I.root (-1
        * a * b⁻¹) 2) by (generalize I.root (-1 * a * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn5) ((L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2)))))
  refine ⟨⟨⟨⟨⟨H2, (L.root_of_nonneg _ Hg1)⟩,
      (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2))))⟩, hn3⟩, ⟨⟨H2, (L.root_of_nonneg _ Hg1)⟩, (L.root_ne (L.root_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (inv_ne_zero (H2))))⟩, hn6⟩, ⟨mul_ne_zero (by norm_num) (H1), mul_ne_zero (by norm_num) (H1)⟩, ?_⟩
  have hs1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.root_of_nonneg _ Hg1)]; field_simp
  generalize I.root (-1 * a * b⁻¹) 2 = X1 at *
  obtain rfl : a = -(b * X1 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * v * X1⁻¹ = D1 at *
  generalize eD2 : 1 + v * X1⁻¹ = D2 at *
  generalize eD3 : (-(b * X1 ^ 2)) + b * v ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule59_nondegenerate_fractional_real : rule59_nondegenerate.HoldsF .real := rule59_nondegenerate_linear Laws.real

theorem rule59_nondegenerate_fractional_complex : rule59_nondegenerate.HoldsF .complex := rule59_nondegenerate_linear Laws.complex

end

end OSR.Rubi.S9_3
