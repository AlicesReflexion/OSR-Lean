module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.5 u (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_1_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 3.1.5 #3 -/
def rule3 : CRule where
  id := "integration.release4173_3_1_5_r3"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:3"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "r", "q", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .or (.ne (.var "q") (.int 1)) (.ne (.var "m") (.int (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203506
  description := "Rubi 4.17.3.0 3.1.5 #3"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #43 -/
def rule4 : CRule where
  id := "integration.rubi_3_1_5_r43"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "r", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .or (.ne (.var "q") (.int 1)) (.ne (.var "m") (.int (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203507
  description := "RUBI 3.1.5 #43"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:43" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#43"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #21 -/
def rule28 : CRule where
  id := "integration.rubi_3_1_5_r21"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Polyx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Polyx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Polyx" (.args [(.var "x")]))]) (.args [])]
  priority := 203509
  description := "RUBI 3.1.5 #21"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:21" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#21"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 3.1.5 #22 -/
def rule31 : CRule where
  id := "integration.rubi_3_1_5_r22"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "AFx" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 203512
  description := "RUBI 3.1.5 #22"
  provenance := migrated "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:22" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#22"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #33 -/
def rule33 : CRule where
  id := "integration.release4173_3_1_5_r33"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:33"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203514
  description := "Rubi 4.17.3.0 3.1.5 #33"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #38 -/
def rule38 : CRule where
  id := "integration.release4173_3_1_5_r38"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:38"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["g", "m", "a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.or (.or (.ne (.var "p") (.int 1)) (.ne (.var "a") (.int 0))) (.eq (.var "d") (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203519
  description := "Rubi 4.17.3.0 3.1.5 #38"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #42 -/
def rule42 : CRule where
  id := "integration.release4173_3_1_5_r42"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203523
  description := "Rubi 4.17.3.0 3.1.5 #42"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#42"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #43 -/
def rule43 : CRule where
  id := "integration.release4173_3_1_5_r43"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:43"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var "r")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203524
  description := "Rubi 4.17.3.0 3.1.5 #43"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#43"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #48 -/
def rule48 : CRule where
  id := "integration.release4173_3_1_5_r48"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:48"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n"]
  conditions := [.or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "m")),
    .or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "q")),
    .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203529
  description := "Rubi 4.17.3.0 3.1.5 #48"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#48"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #49 -/
def rule49 : CRule where
  id := "integration.release4173_3_1_5_r49"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "q") (.int (-1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203530
  description := "Rubi 4.17.3.0 3.1.5 #49"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#49"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.5 #50 -/
def rule50 : CRule where
  id := "integration.release4173_3_1_5_r50"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var "r")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203531
  description := "Rubi 4.17.3.0 3.1.5 #50"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#50"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #42 -/
def listRule42 : CRule where
  id := "integration.rubi_3_1_5_r42"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:42"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "d", "e", "r", "q", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .or (.ne (.var "q") (.int 1)) (.ne (.var "m") (.int (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203542
  description := "RUBI 3.1.5 #42"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:42" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#42"

/-- The heads `listRule42` uses, with their registered meanings. -/
noncomputable def listRule42.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #50 -/
def listRule50 : CRule where
  id := "integration.rubi_3_1_5_r50"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203543
  description := "RUBI 3.1.5 #50"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:50" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#50"

/-- The heads `listRule50` uses, with their registered meanings. -/
noncomputable def listRule50.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #51 -/
def listRule51 : CRule where
  id := "integration.rubi_3_1_5_r51"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:51"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["g", "m", "a", "b", "c", "n", "p", "d", "e", "f", "r"]
  conditions := [.or (.or (.ne (.var "p") (.int 1)) (.ne (.var "a") (.int 0))) (.eq (.var "d") (.int 0)),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))), (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))]
  priority := 203544
  description := "RUBI 3.1.5 #51"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:51" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#51"

/-- The heads `listRule51` uses, with their registered meanings. -/
noncomputable def listRule51.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #53 -/
def listRule53 : CRule where
  id := "integration.rubi_3_1_5_r53"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:53"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "r") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.var "m") (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.int 1) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203545
  description := "RUBI 3.1.5 #53"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:53" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#53"

/-- The heads `listRule53` uses, with their registered meanings. -/
noncomputable def listRule53.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #54 -/
def listRule54 : CRule where
  id := "integration.rubi_3_1_5_r54"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:54"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203546
  description := "RUBI 3.1.5 #54"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:54" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#54"

/-- The heads `listRule54` uses, with their registered meanings. -/
noncomputable def listRule54.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #55 -/
def listRule55 : CRule where
  id := "integration.rubi_3_1_5_r55"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:55"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n"]
  conditions := [.or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "m")),
    .or (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))) (.rat (.var "q")),
    .ne (.var "q") (.int (-1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203547
  description := "RUBI 3.1.5 #55"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:55" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#55"

/-- The heads `listRule55` uses, with their registered meanings. -/
noncomputable def listRule55.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #56 -/
def listRule56 : CRule where
  id := "integration.rubi_3_1_5_r56"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:56"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "q") (.int (-1)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.rat (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.nint (.var "m"))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.var "q")),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.gt (.var "q") (.int 0)),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1))))),
    .or (.or (.eq (.var "p") (.int 1)) (.int (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.pow (.var "m") (.int (-1)))))) (.eq (.app2 .mul (.var "d") (.var "e")) (.int 1)),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203548
  description := "RUBI 3.1.5 #56"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:56" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#56"

/-- The heads `listRule56` uses, with their registered meanings. -/
noncomputable def listRule56.heads : List OSR.HeadSem := []

/-- RUBI 3.1.5 #57 -/
def listRule57 : CRule where
  id := "integration.rubi_3_1_5_r57"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:57"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.var "r")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.int (-1)))) (.var "I1")))]
  independent := ["g", "q", "d", "e", "f", "m", "r", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ne (.var "g") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))), (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203549
  description := "RUBI 3.1.5 #57"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:57" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#57"

/-- The heads `listRule57` uses, with their registered meanings. -/
noncomputable def listRule57.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_1_5
