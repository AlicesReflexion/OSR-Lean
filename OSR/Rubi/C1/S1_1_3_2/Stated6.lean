module

public import OSR.HeadSemantics
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.2 (c x)^m (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.2 #35 -/
def rule35 : CRule where
  id := "integration.release4173_1_1_3_2_r35"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201062
  description := "Rubi 4.17.3.0 1.1.3.2 #35"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#35"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.2 #36 -/
def rule36 : CRule where
  id := "integration.release4173_1_1_3_2_r36"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201063
  description := "Rubi 4.17.3.0 1.1.3.2 #36"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#36"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.2 #37 -/
def rule37 : CRule where
  id := "integration.release4173_1_1_3_2_r37"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int (-1)) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201064
  description := "Rubi 4.17.3.0 1.1.3.2 #37"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#37"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.1.3.2 #38 -/
def rule38 : CRule where
  id := "integration.release4173_1_1_3_2_r38"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201065
  description := "Rubi 4.17.3.0 1.1.3.2 #38"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #89 -/
def rule39 : CRule where
  id := "integration.rubi_1_1_3_2_r89"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .defined (.fn "r" (.args [(.var "a"), (.var "b")]))]
  priority := 201066
  description := "RUBI 1.1.3.2 #89"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:89" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#89"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #90 -/
def rule40 : CRule where
  id := "integration.rubi_1_1_3_2_r90"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)))]
  priority := 201067
  description := "RUBI 1.1.3.2 #90"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:90" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#90"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #92 -/
def rule42 : CRule where
  id := "integration.rubi_1_1_3_2_r92"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:92"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2))),
    .or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))) (.nint (.var "m"))]
  priority := 201069
  description := "RUBI 1.1.3.2 #92"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:92" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#92"

/-- The heads `rule42` uses, with their registered meanings. -/
noncomputable def rule42.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #93 -/
def rule43 : CRule where
  id := "integration.rubi_1_1_3_2_r93"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:93"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b")])) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2))),
    .or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.nint (.var "n"))) (.nint (.var "m"))]
  priority := 201070
  description := "RUBI 1.1.3.2 #93"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:93" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#93"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #94 -/
def rule45 : CRule where
  id := "integration.rubi_1_1_3_2_r94"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:94"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201072
  description := "RUBI 1.1.3.2 #94"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:94" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#94"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #95 -/
def rule46 : CRule where
  id := "integration.rubi_1_1_3_2_r95"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:95"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2)))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.fn "r" (.args [(.var "b"), (.var "a")])) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.app2 .mul (.fn "r" (.args [(.var "b"), (.var "a")])) (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.defined (.fn "s" (.args [(.var "b"), (.var "a")])),
    .ne (.fn "r" (.args [(.var "b"), (.var "a")])) (.int 0)]
  priority := 201073
  description := "RUBI 1.1.3.2 #95"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:95" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#95"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #112 -/
def listRule112 : CRule where
  id := "integration.rubi_1_1_3_2_r112"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:112"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201141
  description := "RUBI 1.1.3.2 #112"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:112" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#112"

/-- The heads `listRule112` uses, with their registered meanings. -/
noncomputable def listRule112.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #113 -/
def listRule113 : CRule where
  id := "integration.rubi_1_1_3_2_r113"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:113"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int (-1)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.var "x"))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.var "m"),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201142
  description := "RUBI 1.1.3.2 #113"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:113" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#113"

/-- The heads `listRule113` uses, with their registered meanings. -/
noncomputable def listRule113.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #114 -/
def listRule114 : CRule where
  id := "integration.rubi_1_1_3_2_r114"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:114"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.int (-1)) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.var "a") (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201143
  description := "RUBI 1.1.3.2 #114"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:114" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#114"

/-- The heads `listRule114` uses, with their registered meanings. -/
noncomputable def listRule114.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

/-- RUBI 1.1.3.2 #115 -/
def listRule115 : CRule where
  id := "integration.rubi_1_1_3_2_r115"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:115"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "m"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.var "m")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.app2 .add (.var "m") (.int 1))) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.app1 .cos (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "k")) (.const .pi)) (.pow (.var "n") (.int (-1)))))) (.var "x"))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]) (.args [(.int 1), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))) (.pow (.int 4) (.int (-1))))])))]
  independent := ["m", "a", "b", "n"]
  conditions := [.ne (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .eq (.app2 .mul (.var "b") (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.fn "s" (.args [(.var "a"), (.var "b"), (.var "n")])) (.var "n"))),
    .int (.app2 .mul (.app2 .add (.var "n") (.int (-2))) (.pow (.int 4) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ge (.var "m") (.int 0),
    .gt (.var "n") (.var "m")]
  priority := 201144
  description := "RUBI 1.1.3.2 #115"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:115" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#115"

/-- The heads `listRule115` uses, with their registered meanings. -/
noncomputable def listRule115.heads : List OSR.HeadSem := [OSR.Heads.finiteSum]

end

end OSR.Rubi.S1_1_3_2
