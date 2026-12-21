module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_3.Lemmas
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.C1.S1_2_3_5.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec29
public import OSR.Toolkit.IntegrationRec30
public import OSR.Toolkit.IntegrationRec318
public import OSR.Toolkit.IntegrationRec43
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_3_2
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_5

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_5_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_5_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "f", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "a") (.var "f"))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 5410
  description := "RUBI 1.2.3.5 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#3"

/-- integration.rubi_1_2_3_5_r6 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_5_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5610
  description := "RUBI 1.2.3.5 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#6"

/-- integration.rubi_1_2_3_5_r7 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_5_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "f", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5620
  description := "RUBI 1.2.3.5 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#7"

/-- integration.rubi_1_2_3_5_r8 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_5_r8_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5630
  description := "RUBI 1.2.3.5 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#8"

/-- integration.rubi_1_2_3_5_r9 with non-degeneracy conditions (numerically checked) -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_5_r9_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "g") (.pow (.var "x") (.var "n3")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "g", "n", "p", "n2", "n3"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 5640
  description := "RUBI 1.2.3.5 #9"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:9" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at d = 1, e = 1, f = 1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r2_counterexample_real and rubi1235r2_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_real : ¬ rule2.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule2.conditions rule2.body rule2.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "n" ∨ s = "p" then 1 else if s = "n2" then 2 else 0) (1 : ℝ) (by simp [rule2, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule2, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule2, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at d = 1, e = 1, f = 1, n = 1, n2 = 2, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r2_counterexample_real and rubi1235r2_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule2.conditions rule2.body rule2.result
  refine not_antiderivHoldsUnder (fun s => if s = "d" ∨ s = "e" ∨ s = "f" ∨ s = "n" ∨ s = "p" then 1 else if s = "n2" then 2 else 0) (1 : ℂ) (by simp [rule2, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule2, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule2, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = -1, d = -1, f = -1, n = -1, n2 = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1235r3_counterexample_real and rubi1235r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_real : ¬ rule3.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule3.conditions rule3.body rule3.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" ∨ s = "d" ∨ s = "f" ∨ s = "n" then -1 else if s = "n2" then -2 else 0) (1 : ℝ) (by simp [rule3, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rule3, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, hw] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule3, Defined, eval, Interp.real, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

/-- counterexample: at b = -1, d = -1, f = -1, n = -1, n2 = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1235r3_counterexample_real and rubi1235r3_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule3.conditions rule3.body rule3.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" ∨ s = "d" ∨ s = "f" ∨ s = "n" then -1 else if s = "n2" then -2 else 0) (1 : ℂ) (by simp [rule3, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rule3, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg, hw] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule3, Defined, eval, Interp.complex, Toolkit.integrationRec29_iv0, Toolkit.integrationRec29_iv1, Toolkit.integrationRec29_iv2, Toolkit.integrationRec29_iv3, Toolkit.integrationRec29_iv4, Toolkit.integrationRec29_ivm1, Toolkit.integrationRec29_ivm2, Toolkit.integrationRec29_ivm3, Toolkit.integrationRec29_ivnat, Toolkit.integrationRec29_ivneg, Toolkit.integrationRec29_ivexnat, Toolkit.integrationRec29_ivexneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at b = 4, e = 2, f = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r6_counterexample_real and rubi1235r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_real : ¬ rule5.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule5.conditions rule5.body rule5.result
  refine not_antiderivHoldsUnder (fun s => if s = "f" then -3 else if s = "e" then 2 else if s = "b" then 4 else 0) (1 : ℝ) (by simp [rule5, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule5, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule5, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = 4, e = 2, f = -3 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r6_counterexample_real and rubi1235r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule5_counterexample_complex : ¬ rule5.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule5.conditions rule5.body rule5.result
  refine not_antiderivHoldsUnder (fun s => if s = "f" then -3 else if s = "e" then 2 else if s = "b" then 4 else 0) (1 : ℂ) (by simp [rule5, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule5, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule5, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = -1, f = -3, g = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r7_counterexample_real and rubi1235r7_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_real : ¬ rule6.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule6.conditions rule6.body rule6.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" then -1 else if s = "f" then -3 else if s = "g" then 2 else 0) (1 : ℝ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule6, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule6, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = -1, f = -3, g = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r7_counterexample_real and rubi1235r7_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule6_counterexample_complex : ¬ rule6.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule6.conditions rule6.body rule6.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" then -1 else if s = "f" then -3 else if s = "g" then 2 else 0) (1 : ℂ) (by simp [rule6, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule6, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule6, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r8_counterexample_real and rubi1235r8_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule7_counterexample_real : ¬ rule7.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule7.conditions rule7.body rule7.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" then -2 else 0) (1 : ℝ) (by simp [rule7, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule7, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule7, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r8_counterexample_real and rubi1235r8_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule7_counterexample_complex : ¬ rule7.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule7.conditions rule7.body rule7.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" then -2 else 0) (1 : ℂ) (by simp [rule7, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule7, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule7, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = -2, p = 4 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r9_counterexample_real and rubi1235r9_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_counterexample_real : ¬ rule8.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" rule8.conditions rule8.body rule8.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" then -2 else if s = "p" then 4 else 0) (1 : ℝ) (by simp [rule8, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule8, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule8, Defined, eval, Interp.real, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

/-- counterexample: at b = -2, p = 4 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1235r9_counterexample_real and rubi1235r9_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rule8_counterexample_complex : ¬ rule8.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule8.conditions rule8.body rule8.result
  refine not_antiderivHoldsUnder (fun s => if s = "b" then -2 else if s = "p" then 4 else 0) (1 : ℂ) (by simp [rule8, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [rule8, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] <;> first | positivity | norm_num) ?_
  intro h
  simp [rule8, Defined, eval, Interp.complex, Toolkit.integrationRec30_iv0, Toolkit.integrationRec30_iv1, Toolkit.integrationRec30_iv2, Toolkit.integrationRec30_iv3, Toolkit.integrationRec30_iv4, Toolkit.integrationRec30_ivm1, Toolkit.integrationRec30_ivm2, Toolkit.integrationRec30_ivm3, Toolkit.integrationRec30_ivnat, Toolkit.integrationRec30_ivneg] at h <;> norm_num at h

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable [CharZero 𝕜]

theorem rubi1235r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule3_nondegenerate.conditions rule3_nondegenerate.body rule3_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule3_nondegenerate.conditions[0]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval] at hn2
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule3_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule3_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have coef1 := hcs (rule3_nondegenerate.conditions[1]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule3_nondegenerate.conditions[2]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule3_nondegenerate.conditions[3]!) (by simp [rule3_nondegenerate])
  simp [rule3_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "d"
  let B := 0
  let D := env "a"
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(0)*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rule3_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.integrationRec318_twice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rule3_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, Toolkit.integrationRec318_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (env "d" * (env "b"*y + 2*env "c"*y^2))*coef1 - y^2*coef2)
    norm_num [rule3_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.integrationRec318_twice]
    simp [A,B,D,T] at hp'
    convert hp' using 1
    funext w
    ring

theorem rubi1235r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule5_nondegenerate.conditions[0]!) (by simp [rule5_nondegenerate])
  simp [rule5_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rule5_nondegenerate.conditions[1]!) (by simp [rule5_nondegenerate])
  simp [rule5_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule5_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule5_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rule5_nondegenerate.conditions[3]!) (by simp [rule5_nondegenerate])
  simp [rule5_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule5_nondegenerate.conditions[4]!) (by simp [rule5_nondegenerate])
  simp [rule5_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule5_nondegenerate.conditions[5]!) (by simp [rule5_nondegenerate])
  simp [rule5_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rule5_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rule5_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, Toolkit.integrationRec318_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [rule5_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r7Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule6_nondegenerate.conditions[0]!) (by simp [rule6_nondegenerate])
  simp [rule6_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rule6_nondegenerate.conditions[1]!) (by simp [rule6_nondegenerate])
  simp [rule6_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule6_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule6_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rule6_nondegenerate.conditions[3]!) (by simp [rule6_nondegenerate])
  simp [rule6_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule6_nondegenerate.conditions[4]!) (by simp [rule6_nondegenerate])
  simp [rule6_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule6_nondegenerate.conditions[5]!) (by simp [rule6_nondegenerate])
  simp [rule6_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(env "f")*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rule6_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rule6_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, Toolkit.integrationRec318_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 - y^2*coef2)
    norm_num [rule6_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule7_nondegenerate.conditions[0]!) (by simp [rule7_nondegenerate])
  simp [rule7_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rule7_nondegenerate.conditions[1]!) (by simp [rule7_nondegenerate])
  simp [rule7_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule7_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule7_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rule7_nondegenerate.conditions[3]!) (by simp [rule7_nondegenerate])
  simp [rule7_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule7_nondegenerate.conditions[4]!) (by simp [rule7_nondegenerate])
  simp [rule7_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule7_nondegenerate.conditions[5]!) (by simp [rule7_nondegenerate])
  simp [rule7_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(env "e")-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(env "e")*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rule7_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rule7_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, Toolkit.integrationRec318_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [rule7_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rubi1235r9Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule8_nondegenerate.conditions rule8_nondegenerate.body rule8_nondegenerate.result := by
  intro env hcs t hF
  have hn2 := hcs (rule8_nondegenerate.conditions[0]!) (by simp [rule8_nondegenerate])
  simp [rule8_nondegenerate, Cond.Holds, Defined, eval] at hn2
  have hn3 := hcs (rule8_nondegenerate.conditions[1]!) (by simp [rule8_nondegenerate])
  simp [rule8_nondegenerate, Cond.Holds, Defined, eval] at hn3
  obtain ⟨n, hn⟩ : ∃ n, I.toInt? (env "n") = some n := by
    cases h : I.toInt? (env "n") with
    | some n => exact ⟨n, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule8_nondegenerate, Defined, eval, h] at hf
  obtain ⟨p, hp⟩ : ∃ p, I.toInt? (env "p") = some p := by
    cases h : I.toInt? (env "p") with
    | some p => exact ⟨p, rfl⟩
    | none => have hf := hF.self_of_nhds; simp [rule8_nondegenerate, Defined, eval, h] at hf
  have en := (I.toInt?_eq _ _).mp hn
  have ep := (I.toInt?_eq _ _).mp hp
  have h2n : I.toInt? (2*env "n") = some (2*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpp : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hinv : I.toInt? (-1) = some (-1) := by simpa using Interp.toInt?_cast I (-1)
  have h2 : I.toInt? 2 = some 2 := by simpa using Interp.toInt?_cast I 2
  have h3n : I.toInt? (3*env "n") = some (3*n) :=
    (I.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have coef1 := hcs (rule8_nondegenerate.conditions[3]!) (by simp [rule8_nondegenerate])
  simp [rule8_nondegenerate, Cond.Holds, Defined, eval, *] at coef1
  have coef2 := hcs (rule8_nondegenerate.conditions[4]!) (by simp [rule8_nondegenerate])
  simp [rule8_nondegenerate, Cond.Holds, Defined, eval, *] at coef2
  have den := hcs (rule8_nondegenerate.conditions[5]!) (by simp [rule8_nondegenerate])
  simp [rule8_nondegenerate, Cond.Holds, Defined, eval, *] at den
  let A := env "a"*env "d"*((n:𝕜)+1)
  let B := env "a"*(0)-env "b"*env "d"*((n:𝕜)*((p:𝕜)+1)+1)
  let D := (env "a")^2*((n:𝕜)+1)
  let T := fun y : 𝕜 => env "d"+(0)*y+(0)*y^2+(env "g")*y^3
  have hD : D ≠ 0 := by simp [D, *]
  have domains : ∀ᶠ w in 𝓝 t, (w ≠ 0 ∨ 0 ≤ n) ∧
      (env "a"+env "b"*w^n+env "c"*(w^n)^2 ≠ 0 ∨ 0 ≤ p) := by
    filter_upwards [hF] with w hw
    norm_num [rule8_nondegenerate, Defined, eval, hn2, hn, hp, h2n, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice] at hw
    exact ⟨or_iff_not_imp_left.mpr (by intro hz; by_contra! hn'; tauto),
      or_iff_not_imp_left.mpr (by intro hz; by_contra! hp'; tauto)⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [domains] with w hw
    obtain ⟨hw, hq⟩ := hw
    norm_num [rule8_nondegenerate, Defined, eval, hn, hpp, h2n, hinv, h2, Toolkit.integrationRec318_twice]
    all_goals first | (simp_all; done) | (obtain hw | hw := hw <;> obtain hq | hq := hq <;> simp_all <;> omega)
  · have hp' := TrinomialPrimitive.derivative t (env "a") (env "b") (env "c") A B D n p
      (T (t^n)) domains.self_of_nhds.1 domains.self_of_nhds.2 hD (by
        dsimp only [A,B,D,T]
        let y := t^n
        linear_combination (-y^3)*coef1 + y^2*coef2)
    norm_num [rule8_nondegenerate, eval, hn2, hn, hp, hpp, h2n, h2, hinv, Toolkit.integrationRec318_twice, hn3, h3n, Toolkit.integrationRec318_thrice]
    simp [A,B,D,T, mul_inv_rev] at hp'
    simp only [en,ep]
    convert hp' using 1
    funext w
    ring

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := rubi1235r3Nondeg_holds .real

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := rubi1235r3Nondeg_holds .complex

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := rubi1235r6Nondeg_holds .real

theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := rubi1235r6Nondeg_holds .complex

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := rubi1235r7Nondeg_holds .real

theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := rubi1235r7Nondeg_holds .complex

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := rubi1235r8Nondeg_holds .real

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := rubi1235r8Nondeg_holds .complex

theorem rule8_nondegenerate_real : rule8_nondegenerate.Holds .real := rubi1235r9Nondeg_holds .real

theorem rule8_nondegenerate_complex : rule8_nondegenerate.Holds .complex := rubi1235r9Nondeg_holds .complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.3.5 #2 when a ≠ 0 -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_5_r2_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "f") (.pow (.var "x") (.var "n2")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7200
  description := "RUBI 1.2.3.5 #2 when a ≠ 0"
  provenance := S1.Helpers.integrationRec43_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.5 #2** with `a ≠ 0`. -/
theorem rubi1235r2Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule2_nondegenerate.conditions rule2_nondegenerate.body rule2_nondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h1 : env "a" * env "e" + -1 * env "b" * env "d" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have h2 : env "a" * env "f" + -1 * env "c" * env "d" * (2 * env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  have hk2n : I.toInt? (2 * env "n") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule2_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, hkn, hkn2, hkp] at h
    refine ⟨fun hj => ?_, fun hq => ?_⟩ <;> tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ≠ 0) →
      Defined I (Function.update env "x" w) rule2_nondegenerate.result := by
    intro w h1 h2
    simp [rule2_nondegenerate, Defined, eval, hkn, hk2n, hkp1, Toolkit.integrationRec43_toInt?_neg_one, ha]
    exact ⟨⟨h1, fun h => h1 (by omega)⟩, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule2_nondegenerate.result =
        env "d" * w * (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ^ (q + 1) *
          (env "a")⁻¹ := by
      intro w
      simp [rule2_nondegenerate, eval, hkn, hk2n, hkp1, Toolkit.integrationRec43_toInt?_neg_one]
    have hEF : eval I (Function.update env "x" t) rule2_nondegenerate.body =
        (env "d" + env "e" * t ^ j + env "f" * t ^ (2 * j)) * (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ q := by
      simp [rule2_nondegenerate, eval, hkn, hkn2, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule2_nondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j)) ^ (q + 1) *
          (env "a")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx2 : t ≠ 0 ∨ 0 ≤ 2 * j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have kA : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.integrationRec43_zpow_succ_of _ _ h', sub_add_cancel]]
        ring
    have kB : ((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1) * t = ((2 * j : ℤ) : 𝕜) * t ^ (2 * j) := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ 2 * j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ (2 * j) = t ^ (2 * j - 1) * t by rw [← Toolkit.integrationRec43_zpow_succ_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j + env "c" * w ^ (2 * j))
        (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * (((2 * j : ℤ) : 𝕜) * t ^ (2 * j - 1))) t :=
      (((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")).add
        ((hasDerivAt_zpow (2 * j) t hx2).const_mul (env "c"))
    refine ((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec43_zpow_succ_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) ^ q = V
    generalize t ^ (j - 1) = R1 at kA ⊢
    generalize t ^ (2 * j - 1) = R2 at kB ⊢
    generalize t ^ j = T1 at kA ⊢
    generalize t ^ (2 * j) = T2 at kB ⊢
    rw [hn, hp] at h1 h2
    push_cast at kB ⊢
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (env "d" * ((q : 𝕜) + 1) * V * env "b") * kA +
      (env "d" * ((q : 𝕜) + 1) * V * env "c") * kB - (V * T1) * h1 - (V * T2) * h2

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real :=
  rubi1235r2Nondeg_holds Interp.real

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex :=
  rubi1235r2Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_3_2.rule14 _root_.OSR.Rubi.S1_2_3_2.rule22
  _root_.OSR.Rubi.S1_2_3_2.rule17 _root_.OSR.Rubi.S1_2_3_2.rule20 _root_.OSR.Rubi.S1_2_3_5.rule2
  _root_.OSR.Rubi.S1_2_3_5.rule3 _root_.OSR.Rubi.S1_2_3_5.rule5 _root_.OSR.Rubi.S1_2_3_5.rule6
  _root_.OSR.Rubi.S1_2_3_5.rule7 _root_.OSR.Rubi.S1_2_3_5.rule8
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The exponents ruled out by the order conditions. -/
theorem real_signs (p : ℝ) : (Interp.real.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
    (Interp.real.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.real]
  exact ⟨fun h => ⟨h.ne', by positivity, by positivity⟩,
    fun h h0 => by linarith⟩

theorem complex_signs (p : ℂ) :
    (Interp.complex.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (Interp.complex.lt p (-1) → p + 1 ≠ 0) := by
  simp only [Interp.complex]
  refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fun h h0 => ?_⟩ <;>
    have h1 := congrArg Complex.re h0 <;> have h2 := h.2.2 <;> simp at h1 h2 <;> linarith

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_3_2.rule14 _root_.OSR.Rubi.S1_2_3_2.rule22
  _root_.OSR.Rubi.S1_2_3_2.rule17 _root_.OSR.Rubi.S1_2_3_2.rule20 _root_.OSR.Rubi.S1_2_3_5.rule2
  _root_.OSR.Rubi.S1_2_3_5.rule3 _root_.OSR.Rubi.S1_2_3_5.rule5 _root_.OSR.Rubi.S1_2_3_5.rule6
  _root_.OSR.Rubi.S1_2_3_5.rule7 _root_.OSR.Rubi.S1_2_3_5.rule8
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.5 #2: the integral of `(d + e x^n + f x^(2 n)) (a + b x^n + c x^(2 n))^p` has one term. -/
theorem rubi1235r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body
      rule2_nondegenerate.result := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha⟩ := hcs
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hN2⟩, hTi⟩, Or.inl ha⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (Toolkit.section1_2_3_2_hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.section1_2_3_2_double combine hN0).2
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = a *
    (d + e * X + f * X ^ 2) := by
    linear_combination -X * h1 - X ^ 2 * h2
  trans U * (d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / (a)
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi1235r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2_3.real_combine

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi1235r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2_3.complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #3: the same with `e = 0`. -/
theorem rubi1235r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨⟨hN, hN2⟩, hTi⟩, Or.inl ha⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (Toolkit.section1_2_3_2_hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.section1_2_3_2_double combine hN0).2
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = X at *
  have key : d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = a *
    (d + f * X ^ 2) := by
    linear_combination (b * d * X + 2 * c * d * X ^ 2) * h1 - X ^ 2 * h2
  trans U * (d * (a + b * X + c * X ^ 2 + (p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / (a)
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi1235r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2_3.real_combine

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi1235r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2_3.complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #6: the integral of a cubic in `x^n` times `(a + b x^n + c x^(2 n))^p` has one term. -/
theorem rubi1235r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).mul (((K.hasDerivAt_var hN0).const_mul _).const_add _)).mul
    (Toolkit.section1_2_3_2_hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.section1_2_3_2_double combine hN0).2
  have hx3 := Toolkit.triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = (a ^ 2 * (n + 1)) *
    (d + e * X + f * X ^ 2 + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 - X ^ 2 * h2
  trans U * ((a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi1235r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2_3.real_combine

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi1235r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2_3.complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #8: the same with `f = 0`. -/
theorem rubi1235r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).mul (((K.hasDerivAt_var hN0).const_mul _).const_add _)).mul
    (Toolkit.section1_2_3_2_hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.section1_2_3_2_double combine hN0).2
  have hx3 := Toolkit.triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2))) = (a ^ 2 * (n + 1)) * (d + e * X + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 + X ^ 2 * h2
  trans U * ((a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    (a + b * X + c * X ^ 2) + (a * e + -(b * d * (n * (p + 1) + 1))) * (n * X) *
    (a + b * X + c * X ^ 2) + (a * d * (n + 1) + (a * e + -(b * d * (n * (p + 1) + 1))) * X) *
    ((p + 1) * (b * (n * X) + c * (2 * n * X ^ 2)))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi1235r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2_3.real_combine

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi1235r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2_3.complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #7: the same with `e = 0`. -/
theorem rubi1235r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body
      rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul
    (((K.hasDerivAt_var hN0).const_mul _).neg.const_add _)).mul
      (Toolkit.section1_2_3_2_hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.section1_2_3_2_double combine hN0).2
  have hx3 := Toolkit.triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) = (a ^ 2 * (n + 1)) * (d + f * X ^ 2 + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 - X ^ 2 * h2
  trans U * (d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi1235r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2_3.real_combine

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi1235r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2_3.complex_combine

omit [CharZero 𝕜] in
/-- 1.2.3.5 #9: the same with `e = f = 0`. -/
theorem rubi1235r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule8_nondegenerate.conditions
      rule8_nondegenerate.body
      rule8_nondegenerate.result := by
  intro env hcs t hF
  simp [rule8_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "n2" = n2, env "n3" = n3 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, rfl, -, h1, h2, ha, hn⟩ := hcs
  obtain ⟨-, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨ha, hn⟩⟩, ?_⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul
    (((K.hasDerivAt_var hN0).const_mul _).neg.const_add _)).mul
      (Toolkit.section1_2_3_2_hasDerivAt_trinomial K hN0 hN2.self_of_nhds
    hTi.self_of_nhds)).mul_const _).congr_deriv ?_
  have ha1 : a ≠ 0 := fun h => ha (by rw [h]; ring)
  simp only [Pi.mul_apply, Pi.neg_apply]
  rw [K.pow_add_one p hT0]
  have hx2 := (Toolkit.section1_2_3_2_double combine hN0).2
  have hx3 := Toolkit.triple combine hN0
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  rw [hx3]
  generalize P.pow t n = X at *
  have key : d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2)))) = (a ^ 2 * (n + 1)) * (d + g * X ^ 3) := by
    linear_combination -X ^ 3 * h1 + X ^ 2 * h2
  trans U * (d * ((a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * (a + b * X + c * X ^ 2) +
    (-(b * (n * (p + 1) + 1))) * (n * X) * (a + b * X + c * X ^ 2) +
    (a * (n + 1) + (-(b * (n * (p + 1) + 1))) * X) * ((p + 1) *
    (b * (n * X) + c * (2 * n * X ^ 2))))) / ((a ^ 2 * (n + 1)))
  · generalize a + b * X + c * X ^ 2 = z at hT0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rule8_nondegenerate_fractional_real : rule8_nondegenerate.HoldsF .real :=
  rubi1235r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_2_3.real_combine

theorem rule8_nondegenerate_fractional_complex : rule8_nondegenerate.HoldsF .complex :=
  rubi1235r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_2_3.complex_combine

end

end OSR.Rubi.S1_2_3_5
