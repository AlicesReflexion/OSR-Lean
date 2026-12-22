module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.3 (a+b x^n)^p (c+d x^n)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.3 #17 -/
def rule20 : CRule where
  id := "integration.rubi_1_1_3_3_r17"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int (-1)) (.var "q"))) (.int (-1)))))]
  independent := ["a", "b", "n", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .ge (.var "p") (.app2 .mul (.int (-1)) (.var "q")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201163
  description := "RUBI 1.1.3.3 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#17"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.3 #54 -/
def rule69 : CRule where
  id := "integration.rubi_1_1_3_3_r54"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "p")) (.pow (.fn "v" (.args [(.var "x")])) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.fn "u" (.args [(.var "x")])) (.var "p")) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201187
  description := "RUBI 1.1.3.3 #54"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:54" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#54"

/-- The heads `rule69` uses, with their registered meanings. -/
noncomputable def rule69.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.3 #55 -/
def rule70 : CRule where
  id := "integration.rubi_1_1_3_3_r55"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "u" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "v" (.args [(.var "x")])) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "m") (.pow (.var "p") (.int (-1))))) (.fn "u" (.args [(.var "x")]))) (.var "p")) (.pow (.fn "v" (.args [(.var "x")])) (.var "q"))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "p"),
    .int (.app2 .mul (.var "m") (.pow (.var "p") (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201188
  description := "RUBI 1.1.3.3 #55"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:55" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#55"

/-- The heads `rule70` uses, with their registered meanings. -/
noncomputable def rule70.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_3_3
