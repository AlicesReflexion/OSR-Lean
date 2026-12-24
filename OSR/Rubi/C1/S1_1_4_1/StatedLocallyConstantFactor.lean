module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.4.1: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_1

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.1 #12 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_4_1_r12"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "j") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "j") (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))))) (.var "p"))))]
  independent := ["a", "j", "b", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j"))))))]
  priority := 201427
  description := "RUBI 1.1.4.1 #12"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p.m#12"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_4_1
