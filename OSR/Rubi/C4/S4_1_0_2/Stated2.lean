module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.0.2 (a trg)^m (b tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_0_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.2 #13 -/
def rule15 : CRule where
  id := "integration.rubi_4_1_0_2_r13"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.var "m")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203807
  description := "RUBI 4.1.0.2 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:13" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#13"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 4.1.0.2 #28 -/
def rule31 : CRule where
  id := "integration.rubi_4_1_0_2_r28"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.var "m")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 203822
  description := "RUBI 4.1.0.2 #28"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:28" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#28"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_1_0_2
