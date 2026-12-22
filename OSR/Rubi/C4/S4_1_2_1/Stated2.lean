module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.2.1 (a+b sin)^m (c+d sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_2_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.1 #12 -/
def rule12 : CRule where
  id := "integration.rubi_4_1_2_1_r12"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "m")]))) (.pow (.var "c") (.fn "k" (.args [(.var "m")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.or (.rat (.var "m")) (.nrat (.var "n"))) (.int (.var "n")),
    .or (.or (.nint (.var "m")) (.nrat (.var "n"))) (.int (.var "n")),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203948
  description := "RUBI 4.1.2.1 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:12" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.1 #24 -/
def rule24 : CRule where
  id := "integration.rubi_4_1_2_1_r24"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .rat (.var "n")]
  priority := 203960
  description := "RUBI 4.1.2.1 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:24" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.1 #53 -/
def rule53 : CRule where
  id := "integration.rubi_4_1_2_1_r53"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.var "m"),
    .gt (.var "a") (.int 0),
    .ge (.int 0) (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203989
  description := "RUBI 4.1.2.1 #53"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:53" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#53"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.1 #54 -/
def rule54 : CRule where
  id := "integration.rubi_4_1_2_1_r54"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "e", "f", "m", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.var "m"),
    .ge (.int 0) (.var "a"),
    .int (.fn "k" (.args [(.var "m")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203990
  description := "RUBI 4.1.2.1 #54"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:54" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#54"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.1 #91 -/
def rule94 : CRule where
  id := "integration.rubi_4_1_2_1_r91"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.int (-1)) (.var "m")))) (.pow (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m"))) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "m", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204027
  description := "RUBI 4.1.2.1 #91"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:91" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#91"

/-- The heads `rule94` uses, with their registered meanings. -/
noncomputable def rule94.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.1 #93 -/
def rule98 : CRule where
  id := "integration.rubi_4_1_2_1_r93"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:93"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204029
  description := "RUBI 4.1.2.1 #93"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:93" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#93"

/-- The heads `rule98` uses, with their registered meanings. -/
noncomputable def rule98.heads : List OSR.HeadSem := []

/-- RUBI 4.1.2.1 #94 -/
def rule99 : CRule where
  id := "integration.rubi_4_1_2_1_r94"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204030
  description := "RUBI 4.1.2.1 #94"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:94" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#94"

/-- The heads `rule99` uses, with their registered meanings. -/
noncomputable def rule99.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_1_2_1
