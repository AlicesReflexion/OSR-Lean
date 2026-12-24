module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.1.1: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #6, off a branch cut -/
def rule7_offCut : CRule where
  id := "integration.rubi_4_5_1_1_r6_off_cut"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.var "n")) (.int (-1)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1))))]
  priority := 204993
  description := "RUBI 4.5.1.1 #6, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:6" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#6"

/-- The heads `rule7_offCut` uses, with their registered meanings. -/
noncomputable def rule7_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_1_1
