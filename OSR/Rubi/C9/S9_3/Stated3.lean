module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.3 Miscellaneous integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S9_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.4 #8 -/
def rule37 : CRule where
  id := "integration.rubi_9_4_r8"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.pow (.var "x") (.app2 .add (.var "m") (.int 1)))])) (.pow (.var "x") (.var "m")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0)]
  priority := 208174
  description := "RUBI 9.4 #8"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:8" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#8"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #13 -/
def rule44 : CRule where
  id := "integration.rubi_9_4_r13"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "v0", "v1", "vn", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "b") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208181
  description := "RUBI 9.4 #13"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:13" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#13"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := []

/-- RUBI 9.4 #14 -/
def rule45 : CRule where
  id := "integration.rubi_9_4_r14"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.var "m"))) (.app2 .mul (.var "a") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "m", "v0", "v1", "vn", "n", "p"]
  conditions := [.nint (.var "p"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 208182
  description := "RUBI 9.4 #14"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:14" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#14"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S9_3
