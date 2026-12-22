module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.2 Algebraic function normalization: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_4_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #28 -/
def rule5 : CRule where
  id := "integration.rubi_1_3_4_r28"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:28"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))]
  independent := ["u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203206
  description := "RUBI 1.3.4 #28"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:28" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#28"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #29 -/
def rule6 : CRule where
  id := "integration.rubi_1_3_4_r29"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["c", "m", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203207
  description := "RUBI 1.3.4 #29"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:29" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#29"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #30 -/
def rule7 : CRule where
  id := "integration.rubi_1_3_4_r30"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))))]
  independent := ["u0", "u1", "un", "p", "v0", "v1", "vn", "q"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203208
  description := "RUBI 1.3.4 #30"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:30" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#30"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #31 -/
def rule8 : CRule where
  id := "integration.rubi_1_3_4_r31"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))))]
  independent := ["e", "m", "u0", "u1", "un", "p", "v0", "v1", "vn", "q"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203209
  description := "RUBI 1.3.4 #31"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:31" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#31"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #32 -/
def rule9 : CRule where
  id := "integration.rubi_1_3_4_r32"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.pow (.var "x") (.var "wn")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "m")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.pow (.var "x") (.var "wn")))) (.var "q"))))]
  independent := ["u0", "u1", "un", "m", "v0", "v1", "vn", "p", "w0", "w1", "wn", "q"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "wn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "wn") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203210
  description := "RUBI 1.3.4 #32"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:32" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#32"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #33 -/
def rule10 : CRule where
  id := "integration.rubi_1_3_4_r33"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "r")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "q"))) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "r"))))]
  independent := ["g", "m", "u0", "u1", "un", "p", "v0", "v1", "vn", "q", "z0", "z1", "zn", "r"]
  conditions := [.eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "vn"))) (.int 0),
    .eq (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "zn"))) (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203211
  description := "RUBI 1.3.4 #33"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:33" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#33"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #44 -/
def rule18 : CRule where
  id := "integration.rubi_1_3_4_r44"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:44"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))]
  independent := ["u0", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203219
  description := "RUBI 1.3.4 #44"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:44" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#44"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #45 -/
def rule19 : CRule where
  id := "integration.rubi_1_3_4_r45"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["d", "m", "u0", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203220
  description := "RUBI 1.3.4 #45"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:45" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#45"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #46 -/
def rule20 : CRule where
  id := "integration.rubi_1_3_4_r46"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "v2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "vn"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.app2 .mul (.var "v2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "vn"))))) (.var "p"))))]
  independent := ["u0", "u1", "un", "q", "v0", "v1", "vn", "v2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "v2") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203221
  description := "RUBI 1.3.4 #46"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:46" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#46"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #47 -/
def rule21 : CRule where
  id := "integration.rubi_1_3_4_r47"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "q")) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p"))))]
  independent := ["u0", "u1", "un", "q", "v0", "v1", "vn", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203222
  description := "RUBI 1.3.4 #47"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:47" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#47"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #48 -/
def rule22 : CRule where
  id := "integration.rubi_1_3_4_r48"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["f", "m", "z0", "z1", "zn", "q", "u0", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203223
  description := "RUBI 1.3.4 #48"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:48" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#48"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #49 -/
def rule23 : CRule where
  id := "integration.rubi_1_3_4_r49"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["f", "m", "z0", "z1", "zn", "q", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203224
  description := "RUBI 1.3.4 #49"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:49" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#49"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := []

/-- RUBI 1.4.2 #24 -/
def rule24 : CRule where
  id := "integration.rubi_1_4_2_r24"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["z0", "z1", "zn", "q", "u0", "u1", "un", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203225
  description := "RUBI 1.4.2 #24"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:24" "1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.4.2 #25 -/
def rule25 : CRule where
  id := "integration.rubi_1_4_2_r25"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.var "q"))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["z0", "z1", "zn", "q", "u0", "u1", "un", "p"]
  conditions := [.ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203226
  description := "RUBI 1.4.2 #25"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization:25" "1 Algebraic functions/1.4 Miscellaneous/1.4.2 Algebraic function normalization.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #52 -/
def rule26 : CRule where
  id := "integration.rubi_1_3_4_r52"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:52"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))]
  independent := ["u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203227
  description := "RUBI 1.3.4 #52"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:52" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#52"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #53 -/
def rule27 : CRule where
  id := "integration.rubi_1_3_4_r53"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))))]
  independent := ["d", "m", "u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203228
  description := "RUBI 1.3.4 #53"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:53" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#53"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #54 -/
def rule28 : CRule where
  id := "integration.rubi_1_3_4_r54"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))))]
  independent := ["z0", "z1", "zn", "u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.eq (.app2 .add (.var "zn") (.app2 .mul (.int (-1)) (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "uq"))))) (.int 0),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203229
  description := "RUBI 1.3.4 #54"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:54" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#54"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := []

/-- RUBI 1.3.4 #55 -/
def rule29 : CRule where
  id := "integration.rubi_1_3_4_r55"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "z0") (.app2 .mul (.var "z1") (.pow (.var "x") (.var "zn"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "u0") (.pow (.var "x") (.var "uq"))) (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "un")) (.app2 .mul (.int (-1)) (.var "uq")))))) (.var "p"))))]
  independent := ["f", "m", "z0", "z1", "zn", "u0", "uq", "u1", "un", "u2", "p"]
  conditions := [.eq (.app2 .add (.var "zn") (.app2 .mul (.int (-1)) (.app2 .add (.var "un") (.app2 .mul (.int (-1)) (.var "uq"))))) (.int 0),
    .ne (.var "z1") (.int 0),
    .ne (.var "zn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "uq") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203230
  description := "RUBI 1.3.4 #55"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:55" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#55"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_4_2
