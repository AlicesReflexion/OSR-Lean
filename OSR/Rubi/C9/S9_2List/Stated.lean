module

public import OSR.Heads.DomainConditions
public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 9.2 Derivative integration rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S9_2List

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.2 #1 -/
def listRule1 : CRule where
  id := "integration.rubi_9_2_r1"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:1"
  shape := .antideriv; x := "x"
  body := (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))
  result := (.fn "g" (.args [(.var "x")]))
  priority := 208102
  description := "RUBI 9.2 #1"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:1" "9 Miscellaneous/9.2 Derivative integration rules.m#1"

/-- The heads `listRule1` uses, with their registered meanings. -/
noncomputable def listRule1.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.2 #2 -/
def listRule2 : CRule where
  id := "integration.rubi_9_2_r2"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))))]
  independent := ["c", "F", "a", "b", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208103
  description := "RUBI 9.2 #2"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:2" "9 Miscellaneous/9.2 Derivative integration rules.m#2"

/-- The heads `listRule2` uses, with their registered meanings. -/
noncomputable def listRule2.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.2 #3 -/
def listRule3 : CRule where
  id := "integration.rubi_9_2_r3"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.fn "g" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "p")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))]
  independent := ["c", "F", "a", "b", "p"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 208104
  description := "RUBI 9.2 #3"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:3" "9 Miscellaneous/9.2 Derivative integration rules.m#3"

/-- The heads `listRule3` uses, with their registered meanings. -/
noncomputable def listRule3.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 9.2 #4 -/
def listRule4 : CRule where
  id := "integration.rubi_9_2_r4"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a", "b"]
  priority := 208105
  description := "RUBI 9.2 #4"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:4" "9 Miscellaneous/9.2 Derivative integration rules.m#4"

/-- The heads `listRule4` uses, with their registered meanings. -/
noncomputable def listRule4.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.2 #5 -/
def listRule5 : CRule where
  id := "integration.rubi_9_2_r5"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.var "b") (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a", "b"]
  priority := 208106
  description := "RUBI 9.2 #5"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:5" "9 Miscellaneous/9.2 Derivative integration rules.m#5"

/-- The heads `listRule5` uses, with their registered meanings. -/
noncomputable def listRule5.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 9.2 #6 -/
def listRule6 : CRule where
  id := "integration.rubi_9_2_r6"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.fn "g" (.args [(.var "x")]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 208107
  description := "RUBI 9.2 #6"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:6" "9 Miscellaneous/9.2 Derivative integration rules.m#6"

/-- The heads `listRule6` uses, with their registered meanings. -/
noncomputable def listRule6.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 9.2 #7 -/
def listRule7 : CRule where
  id := "integration.rubi_9_2_r7"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.fn "g" (.args [(.var "x")]))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")]))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0)]
  priority := 208108
  description := "RUBI 9.2 #7"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:7" "9 Miscellaneous/9.2 Derivative integration rules.m#7"

/-- The heads `listRule7` uses, with their registered meanings. -/
noncomputable def listRule7.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable]

/-- RUBI 9.2 #8 -/
def listRule8 : CRule where
  id := "integration.rubi_9_2_r8"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.fn "g" (.args [(.var "x")]))])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.fn "g" (.args [(.var "x")])))]
  conditions := [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.fn "g" (.args [(.var "x")]))]) (.args [])]
  priority := 208109
  description := "RUBI 9.2 #8"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:8" "9 Miscellaneous/9.2 Derivative integration rules.m#8"

/-- The heads `listRule8` uses, with their registered meanings. -/
noncomputable def listRule8.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.definedNear]

/-- RUBI 9.2 #9 -/
def listRule9 : CRule where
  id := "integration.rubi_9_2_r9"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "a") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a"]
  conditions := [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))]) (.args [])]
  priority := 208110
  description := "RUBI 9.2 #9"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:9" "9 Miscellaneous/9.2 Derivative integration rules.m#9"

/-- The heads `listRule9` uses, with their registered meanings. -/
noncomputable def listRule9.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.definedNear]

/-- RUBI 9.2 #10 -/
def listRule10 : CRule where
  id := "integration.rubi_9_2_r10"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "a") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a"]
  conditions := [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))]) (.args [])]
  priority := 208111
  description := "RUBI 9.2 #10"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:10" "9 Miscellaneous/9.2 Derivative integration rules.m#10"

/-- The heads `listRule10` uses, with their registered meanings. -/
noncomputable def listRule10.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.definedNear]

/-- RUBI 9.2 #11 -/
def listRule11 : CRule where
  id := "integration.rubi_9_2_r11"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "a") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")]))))]
  independent := ["a"]
  conditions := [.pred ⟨"osr1", "defined_near"⟩ "x" (.args [(.fn "u" (.args [(.var "x")])), (.app2 .mul (.fn "f" (.args [(.var "x")])) (.fn "g" (.args [(.var "x")])))]) (.args [])]
  priority := 208112
  description := "RUBI 9.2 #11"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:11" "9 Miscellaneous/9.2 Derivative integration rules.m#11"

/-- The heads `listRule11` uses, with their registered meanings. -/
noncomputable def listRule11.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.definedNear]

/-- RUBI 9.2 #12 -/
def listRule12 : CRule where
  id := "integration.rubi_9_2_r12"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:12"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "b") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["p", "a", "b"]
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208113
  description := "RUBI 9.2 #12"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:12" "9 Miscellaneous/9.2 Derivative integration rules.m#12"

/-- The heads `listRule12` uses, with their registered meanings. -/
noncomputable def listRule12.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

/-- RUBI 9.2 #13 -/
def listRule13 : CRule where
  id := "integration.rubi_9_2_r13"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "b") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["p", "a", "b"]
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208114
  description := "RUBI 9.2 #13"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:13" "9 Miscellaneous/9.2 Derivative integration rules.m#13"

/-- The heads `listRule13` uses, with their registered meanings. -/
noncomputable def listRule13.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

/-- RUBI 9.2 #14 -/
def listRule14 : CRule where
  id := "integration.rubi_9_2_r14"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "a") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["q", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.var "b"),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208115
  description := "RUBI 9.2 #14"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:14" "9 Miscellaneous/9.2 Derivative integration rules.m#14"

/-- The heads `listRule14` uses, with their registered meanings. -/
noncomputable def listRule14.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

/-- RUBI 9.2 #15 -/
def listRule15 : CRule where
  id := "integration.rubi_9_2_r15"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")])))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.var "b") (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.fn "g" (.args [(.var "x")]))))]
  independent := ["p", "a", "b"]
  conditions := [.eq (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208116
  description := "RUBI 9.2 #15"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:15" "9 Miscellaneous/9.2 Derivative integration rules.m#15"

/-- The heads `listRule15` uses, with their registered meanings. -/
noncomputable def listRule15.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

/-- RUBI 9.2 #16 -/
def listRule16 : CRule where
  id := "integration.rubi_9_2_r16"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["p", "q", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208117
  description := "RUBI 9.2 #16"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:16" "9 Miscellaneous/9.2 Derivative integration rules.m#16"

/-- The heads `listRule16` uses, with their registered meanings. -/
noncomputable def listRule16.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

/-- RUBI 9.2 #17 -/
def listRule17 : CRule where
  id := "integration.rubi_9_2_r17"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:17"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["p", "q", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208118
  description := "RUBI 9.2 #17"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:17" "9 Miscellaneous/9.2 Derivative integration rules.m#17"

/-- The heads `listRule17` uses, with their registered meanings. -/
noncomputable def listRule17.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

/-- RUBI 9.2 #18 -/
def listRule18 : CRule where
  id := "integration.rubi_9_2_r18"; legacyId := some "rubi:9 Miscellaneous/9.2 Derivative integration rules:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1))))])) (.pow (.fn "f" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "g" (.args [(.var "x")])) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.fn "u" (.args [(.var "x")])))]
  substs := [("I1", (.app2 .mul (.pow (.fn "f" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1))) (.pow (.fn "g" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["p", "q", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "a") (.app2 .add (.var "q") (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))),
    .ne (.var "p") (.int (-1)),
    .or (.pred ⟨"osr1", "open_domain"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [])) (.pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "f" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "g" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "b") (.fn "f" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "g" (.args [(.var "x")]))]) (.args [(.var "x")])))), (.int 0)]) (.args []))]
  priority := 208119
  description := "RUBI 9.2 #18"
  provenance := migrated "rubi:9 Miscellaneous/9.2 Derivative integration rules:18" "9 Miscellaneous/9.2 Derivative integration rules.m#18"

/-- The heads `listRule18` uses, with their registered meanings. -/
noncomputable def listRule18.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.apart, OSR.Heads.openDomain]

end

end OSR.Rubi.S9_2List
