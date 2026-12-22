module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticF
public import OSR.Heads.Rational
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.1 (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.1 #8 -/
def rule8 : CRule where
  id := "integration.release4173_1_1_3_1_r8"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200975
  description := "Rubi 4.17.3.0 1.1.3.1 #8"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.1 #9 -/
def rule9 : CRule where
  id := "integration.release4173_1_1_3_1_r9"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200976
  description := "Rubi 4.17.3.0 1.1.3.1 #9"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.1 #10 -/
def rule10 : CRule where
  id := "integration.release4173_1_1_3_1_r10"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200977
  description := "Rubi 4.17.3.0 1.1.3.1 #10"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.1 #11 -/
def rule11 : CRule where
  id := "integration.release4173_1_1_3_1_r11"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200978
  description := "Rubi 4.17.3.0 1.1.3.1 #11"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #53 -/
def rule12 : CRule where
  id := "integration.rubi_1_1_3_1_r53"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200979
  description := "RUBI 1.1.3.1 #53"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:53" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#53"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #54 -/
def rule13 : CRule where
  id := "integration.rubi_1_1_3_1_r54"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ge (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200980
  description := "RUBI 1.1.3.1 #54"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:54" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#54"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #55 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_3_1_r55"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 2) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))))) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))) (.int 1),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200981
  description := "RUBI 1.1.3.1 #55"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:55" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#55"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #56 -/
def rule15 : CRule where
  id := "integration.rubi_1_1_3_1_r56"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))) (.int 1),
    .ge (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 200982
  description := "RUBI 1.1.3.1 #56"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:56" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#56"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #57 -/
def rule19 : CRule where
  id := "integration.rubi_1_1_3_1_r57"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:57"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.app2 .root (.int 3) (.int 2))))])))
  independent := ["a", "b"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200983
  description := "RUBI 1.1.3.1 #57"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:57" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#57"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #58 -/
def rule22 : CRule where
  id := "integration.rubi_1_1_3_1_r58"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:58"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x"))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.int (-1))))), (.app2 .add (.int (-7)) (.app2 .mul (.int 4) (.app2 .root (.int 3) (.int 2))))])))
  independent := ["a", "b"]
  conditions := [.gt (.int 0) (.var "a"),
    .ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200984
  description := "RUBI 1.1.3.1 #58"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:58" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#58"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 1.1.3.1 #62 -/
def rule28 : CRule where
  id := "integration.rubi_1_1_3_1_r62"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 4)))) (.pow (.pow (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.int (-1))))), (.app2 .mul (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.pow (.int 4) (.int (-1))))])))
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200990
  description := "RUBI 1.1.3.1 #62"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:62" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#62"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- Rubi 4.17.3.0 1.1.3.1 #53 -/
def rule53 : CRule where
  id := "integration.release4173_1_1_3_1_r53"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:53"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201010
  description := "Rubi 4.17.3.0 1.1.3.1 #53"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#53"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 1.1.3.1 #54 -/
def rule54 : CRule where
  id := "integration.release4173_1_1_3_1_r54"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:54"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201011
  description := "Rubi 4.17.3.0 1.1.3.1 #54"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#54"

/-- The heads `rule54` uses, with their registered meanings. -/
noncomputable def rule54.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- Rubi 4.17.3.0 1.1.3.1 #55 -/
def rule55 : CRule where
  id := "integration.release4173_1_1_3_1_r55"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:55"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.nrat (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201012
  description := "Rubi 4.17.3.0 1.1.3.1 #55"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#55"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #50 -/
def listRule50 : CRule where
  id := "integration.rubi_1_1_3_1_r50"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201022
  description := "RUBI 1.1.3.1 #50"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:50" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#50"

/-- The heads `listRule50` uses, with their registered meanings. -/
noncomputable def listRule50.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #51 -/
def listRule51 : CRule where
  id := "integration.rubi_1_1_3_1_r51"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:51"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))]
  substs := [("I1", (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.nrat (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201023
  description := "RUBI 1.1.3.1 #51"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#51"

/-- The heads `listRule51` uses, with their registered meanings. -/
noncomputable def listRule51.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.1 #65 -/
def listRule65 : CRule where
  id := "integration.rubi_1_1_3_1_r65"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:65"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201025
  description := "RUBI 1.1.3.1 #65"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:65" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#65"

/-- The heads `listRule65` uses, with their registered meanings. -/
noncomputable def listRule65.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.1 #67 -/
def listRule67 : CRule where
  id := "integration.rubi_1_1_3_1_r67"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201027
  description := "RUBI 1.1.3.1 #67"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:67" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#67"

/-- The heads `listRule67` uses, with their registered meanings. -/
noncomputable def listRule67.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #68 -/
def listRule68 : CRule where
  id := "integration.rubi_1_1_3_1_r68"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 3))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201028
  description := "RUBI 1.1.3.1 #68"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:68" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#68"

/-- The heads `listRule68` uses, with their registered meanings. -/
noncomputable def listRule68.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #69 -/
def listRule69 : CRule where
  id := "integration.rubi_1_1_3_1_r69"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201029
  description := "RUBI 1.1.3.1 #69"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:69" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#69"

/-- The heads `listRule69` uses, with their registered meanings. -/
noncomputable def listRule69.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.1 #70 -/
def listRule70 : CRule where
  id := "integration.rubi_1_1_3_1_r70"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201030
  description := "RUBI 1.1.3.1 #70"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:70" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#70"

/-- The heads `listRule70` uses, with their registered meanings. -/
noncomputable def listRule70.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

end

end OSR.Rubi.S1_1_3_1
