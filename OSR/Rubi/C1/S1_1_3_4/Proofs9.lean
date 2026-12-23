module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.LinearCombination
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_4.Stated5
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

end OSR.Rubi.S1_1_3_4

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 1.1.3.4 #85, with -a b^(-1) ≥ 0. -/
def rule53_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_4_r85_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"),
      (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 201243
  description := "RUBI 1.1.3.4 #85"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:85" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#85"

/-- The heads `rule53_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule53_nondegenerate.heads : List OSR.HeadSem := rule53.heads

theorem rule53_nondegenerate_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule53_nondegenerate.conditions rule53_nondegenerate.body rule53_nondegenerate.result rule53_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule53_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF,
    evalArgsF, DefinedArgsF, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, ⟨hs, hs0⟩, ha, hb, -, -, -, hab⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.root_of_nonneg _ hab
  have h4 := L.root_sq _ h3
  generalize I.root (-1 * a * b⁻¹) 2 = r at *
  generalize I.root (c + d * x ^ 4) 2 = X at *
  generalize I.ext.fn "s" [a, b] = s at *
  have h5 : a = -b * r ^ 2 := by rw [h4]; field_simp
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : a + b * x ^ 4 = -b * ((r + x ^ 2) * (r + -1 * x ^ 2)) := by linear_combination h5
  rw [e1] at h8
  obtain ⟨h10, h11⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h8)
  have e2 : s * r + s * x ^ 2 = s * (r + x ^ 2) := by ring
  have e3 : s * r + -1 * s * x ^ 2 = s * (r + -1 * x ^ 2) := by ring
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  rw [e1, e2, e3]
  refine ⟨⟨⟨⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h10) h9⟩,
    ⟨⟨⟨hs, hb, h3⟩, hs⟩, h1⟩, mul_ne_zero (mul_ne_zero hs0 h11) h9⟩, ⟨⟨hs, h2b⟩, hs, h2b⟩, ?_⟩
  generalize eA : r + x ^ 2 = A at *
  generalize eB : r + -1 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring


theorem rule53_nondegenerate_v2fractional_real : CRule.HoldsFX rule53_nondegenerate.heads rule53_nondegenerate .real :=
  ⟨by simp [Supported, rule53_nondegenerate.heads, rule53.heads],
      fun E _ => rule53_nondegenerate_linear (NearLaws.realWith E)⟩

theorem rule53_nondegenerate_v2fractional_complex : CRule.HoldsFX rule53_nondegenerate.heads rule53_nondegenerate .complex :=
  ⟨by simp [Supported, rule53_nondegenerate.heads, rule53.heads],
      fun E _ => rule53_nondegenerate_linear (NearLaws.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_4
