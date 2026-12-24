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

/-- RUBI 3.1.5 #48 -/
def rule29 : CRule where
  id := "integration.rubi_3_1_5_r48"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203510
  description := "RUBI 3.1.5 #48"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:48" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#48"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 3.1.5 #49 -/
def rule30 : CRule where
  id := "integration.rubi_3_1_5_r49"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203511
  description := "RUBI 3.1.5 #49"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:49" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#49"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 3.1.5 #59 -/
def rule59 : CRule where
  id := "integration.release4173_3_1_5_r59"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:59"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203540
  description := "Rubi 4.17.3.0 3.1.5 #59"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#59"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 3.1.5 #60 -/
def rule60 : CRule where
  id := "integration.release4173_3_1_5_r60"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:60"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203541
  description := "Rubi 4.17.3.0 3.1.5 #60"
  provenance := release "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#60"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 3.1.5 #58 -/
def listRule58 : CRule where
  id := "integration.rubi_3_1_5_r58"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:58"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])) (.var "m")))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203550
  description := "RUBI 3.1.5 #58"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:58" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#58"

/-- The heads `listRule58` uses, with their registered meanings. -/
noncomputable def listRule58.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 3.1.5 #59 -/
def listRule59 : CRule where
  id := "integration.rubi_3_1_5_r59"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:59"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))),
    ("I2", (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "I1")))]
  independent := ["d", "e", "f", "a", "b", "c", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203551
  description := "RUBI 3.1.5 #59"
  provenance := migratedList "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:59" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#59"

/-- The heads `listRule59` uses, with their registered meanings. -/
noncomputable def listRule59.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S3_1_5
