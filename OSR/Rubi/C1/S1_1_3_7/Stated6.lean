module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticE
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.7 P(x) (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.7 #21 -/
def rule12 : CRule where
  id := "integration.rubi_1_1_3_7_r21"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int 2) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3))),
    .ne (.var "a") (.int 0)]
  priority := 201341
  description := "RUBI 1.1.3.7 #21"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:21" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#21"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.7 #22 -/
def rule13 : CRule where
  id := "integration.rubi_1_1_3_7_r22"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.var "A") (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "A")) (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.app2 .add (.app2 .mul (.var "B") (.fn "r" (.args [(.var "a"), (.var "b")]))) (.app2 .mul (.var "A") (.fn "s" (.args [(.var "a"), (.var "b")]))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2)) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3))),
    .ne (.var "a") (.int 0)]
  priority := 201342
  description := "RUBI 1.1.3.7 #22"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:22" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#22"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.7 #38 -/
def rule29 : CRule where
  id := "integration.rubi_1_1_3_7_r38"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:38"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 3))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.int 2))) (.var "d")) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.app2 .root (.int 3) (.int 2))))]))))
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 0),
    .defined (.app1 .ln (.var "a")),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.int 5) (.app2 .mul (.int (-3)) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "d") (.int 3)))]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))), (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1))))]
  priority := 201358
  description := "RUBI 1.1.3.7 #38"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:38" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#38"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.7 #39 -/
def rule30 : CRule where
  id := "integration.rubi_1_1_3_7_r39"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.fn "r" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))))) (.var "d")) (.fn "s" (.args [(.var "b"), (.var "a")])))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201359
  description := "RUBI 1.1.3.7 #39"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:39" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#39"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.7 #40 -/
def rule31 : CRule where
  id := "integration.rubi_1_1_3_7_r40"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:40"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 3))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .root (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.int 2))) (.var "d")) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.int 4) (.app2 .root (.int 3) (.int 2))))]))))
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 0),
    .defined (.app1 .ln (.app2 .mul (.int (-1)) (.var "a"))),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.int 5) (.app2 .mul (.int 3) (.app2 .root (.int 3) (.int 2))))) (.var "a")) (.pow (.var "d") (.int 3)))]
  offCutComplex := [(.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "d"), (.var "c")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1)))))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .add (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "d"), (.var "c")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "c")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.var "c") (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1))))]
  priority := 201360
  description := "RUBI 1.1.3.7 #40"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:40" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#40"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.7 #41 -/
def rule32 : CRule where
  id := "integration.rubi_1_1_3_7_r41"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.fn "r" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2)))) (.var "d")) (.fn "s" (.args [(.var "b"), (.var "a")])))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201361
  description := "RUBI 1.1.3.7 #41"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:41" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#41"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_3_7
