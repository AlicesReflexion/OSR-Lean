module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: variants for ℝ

The factor in front of the new integral has a real value because `m` is an integer or `b d g i > 0`: then the three
powers in it have positive bases. -/

namespace OSR.Rubi.S3_2_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 3.2.2 #5 for `m ∈ ℤ` or `b d g i > 0`. -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r5_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "i") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "m", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.var "i")) (.int 0))]
  priority := 19642
  description := "RUBI 3.2.2 #5"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:5" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#5"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := []

/-- RUBI 3.2.2 #6 for `m ∈ ℤ` or `b d g i > 0`. -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_3_2_2_r6_nondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "i") (.int 2)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["f", "g", "m", "h", "i", "q", "A", "B", "e", "a", "b", "n", "c", "d", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.var "i")) (.int 0))]
  priority := 203581
  description := "RUBI 3.2.2 #6"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:6" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#6"

/-- The heads `rule6_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule6_nondegenerate.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_2_2
