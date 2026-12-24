module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.1.4.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_3

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.3 #9 -/
def rule9 : CRule where
  id := "integration.rubi_1_1_4_3_r9"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "jn")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))) (.app2 .mul (.var "j") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")]))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["e", "m", "a", "j", "b", "jn", "p", "c", "d", "n", "q"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .int (.fn "k1" (.args [(.var "p")])),
    .eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  priority := 201458
  description := "RUBI 1.1.4.3 #9"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_4_3
