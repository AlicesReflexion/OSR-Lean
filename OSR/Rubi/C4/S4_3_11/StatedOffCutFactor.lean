module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.11: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi.S4_3_11

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.11 #15, off a branch cut -/
def rule19_offCut : CRule where
  id := "integration.rubi_4_3_11_r15_off_cut"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 204974
  description := "RUBI 4.3.11 #15, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:15" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#15"

/-- The heads `rule19_offCut` uses, with their registered meanings. -/
noncomputable def rule19_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.3.11 #16, off a branch cut -/
def rule20_offCut : CRule where
  id := "integration.rubi_4_3_11_r16_off_cut"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 204975
  description := "RUBI 4.3.11 #16, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:16" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#16"

/-- The heads `rule20_offCut` uses, with their registered meanings. -/
noncomputable def rule20_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_3_11
