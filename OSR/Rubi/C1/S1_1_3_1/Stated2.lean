module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.1 (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.1 #3 -/
def rule3 : CRule where
  id := "integration.release4173_1_1_3_1_r3"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200972
  description := "Rubi 4.17.3.0 1.1.3.1 #3"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- Rubi 4.17.3.0 1.1.3.1 #4 -/
def rule4 : CRule where
  id := "integration.release4173_1_1_3_1_r4"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200973
  description := "Rubi 4.17.3.0 1.1.3.1 #4"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #39 -/
def rule34 : CRule where
  id := "integration.rubi_1_1_3_1_r39"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n")))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200995
  description := "RUBI 1.1.3.1 #39"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:39" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#39"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #63 -/
def rule37 : CRule where
  id := "integration.rubi_1_1_3_1_r63"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:63"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200998
  description := "RUBI 1.1.3.1 #63"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:63" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#63"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #43 -/
def rule45 : CRule where
  id := "integration.rubi_1_1_3_1_r43"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:43"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "n", "p"]
  conditions := [.or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .nint (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .or (.nint (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p"))) (.ge (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 0)),
    .nint (.var "p"),
    .ge (.int 0) (.var "a"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201003
  description := "RUBI 1.1.3.1 #43"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:43" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#43"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #46 -/
def rule48 : CRule where
  id := "integration.rubi_1_1_3_1_r46"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a1")) (.var "a2")) (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0),
    .gt (.var "p") (.int 0),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201005
  description := "RUBI 1.1.3.1 #46"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:46" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#46"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #47 -/
def rule49 : CRule where
  id := "integration.rubi_1_1_3_1_r47"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a1")) (.var "a2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a1")) (.var "a2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "n")),
    .gt (.app2 .mul (.int 2) (.var "n")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201006
  description := "RUBI 1.1.3.1 #47"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:47" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#47"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #64 -/
def rule51 : CRule where
  id := "integration.rubi_1_1_3_1_r64"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:64"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.int 2) (.var "n"))])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.int 2) (.var "n"))])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.int 2) (.var "n"))])) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.int 2) (.var "n"))])) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .mul (.int 2) (.var "n"))])) (.int (-1))))))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .rat (.app2 .mul (.int 2) (.var "n")),
    .nint (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201008
  description := "RUBI 1.1.3.1 #64"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:64" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#64"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #49 -/
def rule52 : CRule where
  id := "integration.rubi_1_1_3_1_r49"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201009
  description := "RUBI 1.1.3.1 #49"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:49" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#49"

/-- The heads `rule52` uses, with their registered meanings. -/
noncomputable def rule52.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 1.1.3.1 #57 -/
def rule57 : CRule where
  id := "integration.release4173_1_1_3_1_r57"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:57"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "q") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")]))))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")])) (.int (-1))))))]
  independent := ["a", "b", "d", "q", "n", "p"]
  conditions := [.rat (.var "q"),
    .nint (.var "q"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201014
  description := "Rubi 4.17.3.0 1.1.3.1 #57"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#57"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #1 -/
def listRule1 : CRule where
  id := "integration.rubi_1_1_3_1_r1"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["b", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201015
  description := "RUBI 1.1.3.1 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#1"

/-- The heads `listRule1` uses, with their registered meanings. -/
noncomputable def listRule1.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #7 -/
def listRule7 : CRule where
  id := "integration.rubi_1_1_3_1_r7"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 2))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 2))) (.int (.app2 .mul (.int 3) (.var "p")))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.eq (.var "n") (.int 2))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.int (.app2 .mul (.int 3) (.var "p")))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201018
  description := "RUBI 1.1.3.1 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#7"

/-- The heads `listRule7` uses, with their registered meanings. -/
noncomputable def listRule7.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #11 -/
def listRule11 : CRule where
  id := "integration.rubi_1_1_3_1_r11"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 2))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 2))) (.int (.app2 .mul (.int 3) (.var "p")))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.eq (.var "n") (.int 2))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.int (.app2 .mul (.int 3) (.var "p")))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201019
  description := "RUBI 1.1.3.1 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#11"

/-- The heads `listRule11` uses, with their registered meanings. -/
noncomputable def listRule11.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #66 -/
def listRule66 : CRule where
  id := "integration.rubi_1_1_3_1_r66"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:66"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "q") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")]))))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "q")])) (.int (-1))))))]
  independent := ["a", "b", "d", "q", "n", "p"]
  conditions := [.rat (.var "q"),
    .nint (.var "q"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201026
  description := "RUBI 1.1.3.1 #66"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:66" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#66"

/-- The heads `listRule66` uses, with their registered meanings. -/
noncomputable def listRule66.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end

end OSR.Rubi.S1_1_3_1
