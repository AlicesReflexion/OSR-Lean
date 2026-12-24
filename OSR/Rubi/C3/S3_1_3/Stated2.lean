module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.1.3 (d+e x^r)^q (a+b log(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_1_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.1.3 #17 -/
def rule1 : CRule where
  id := "integration.rubi_3_1_3_r17"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:17"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "r", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203450
  description := "RUBI 3.1.3 #17"
  provenance := migratedList "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:17" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#17"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := []

/-- RUBI 3.1.3 #19 -/
def rule14 : CRule where
  id := "integration.rubi_3_1_3_r19"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:19"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "I1") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "n", "d", "e"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203461
  description := "RUBI 3.1.3 #19"
  provenance := migratedList "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:19" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#19"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 3.1.3 #19 -/
def rule19 : CRule where
  id := "integration.release4173_3_1_3_r19"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:19"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "r", "q", "a", "b", "c", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.var "q")),
    .int (.var "r"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203466
  description := "Rubi 4.17.3.0 3.1.3 #19"
  provenance := release "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

/-- RUBI 3.1.3 #21 -/
def rule20 : CRule where
  id := "integration.rubi_3_1_3_r21"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))))]
  independent := ["d", "e", "r", "q", "a", "b", "c", "n", "p"]
  conditions := [.int (.var "q"),
    .or (.gt (.var "q") (.int 0)) (.int (.var "p")),
    .or (.gt (.var "q") (.int 0)) (.gt (.var "p") (.int 0)),
    .or (.gt (.var "q") (.int 0)) (.int (.var "r")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203467
  description := "RUBI 3.1.3 #21"
  provenance := migratedList "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:21" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#21"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 3.1.3 #18 -/
def listRule18 : CRule where
  id := "integration.rubi_3_1_3_r18"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:18"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "r", "q", "a", "b", "c", "n"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203470
  description := "RUBI 3.1.3 #18"
  provenance := migratedList "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:18" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#18"

/-- The heads `listRule18` uses, with their registered meanings. -/
noncomputable def listRule18.heads : List OSR.HeadSem := []

/-- RUBI 3.1.3 #20 -/
def listRule20 : CRule where
  id := "integration.rubi_3_1_3_r20"; legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:20"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "e", "r", "q", "a", "b", "c", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.var "q")),
    .int (.var "r"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
  priority := 203471
  description := "RUBI 3.1.3 #20"
  provenance := migratedList "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:20" "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#20"

/-- The heads `listRule20` uses, with their registered meanings. -/
noncomputable def listRule20.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_1_3
