module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.10 (c+d x)^m (a+b sec)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_5_10

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.10 #13 -/
def rule13 : CRule where
  id := "integration.rubi_4_5_10_r13"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))))]
  independent := ["c", "d", "m", "e", "f", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205414
  description := "RUBI 4.5.10 #13"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:13" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_5_10
