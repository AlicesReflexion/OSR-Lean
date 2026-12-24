module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.2 (c x)^m (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_1_1_3_2_r2"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1))))
  independent := ["m", "a", "b", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "n")])) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201032
  description := "RUBI 1.1.3.2 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #91 -/
def rule41 : CRule where
  id := "integration.rubi_1_1_3_2_r91"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "b")) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 3))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "b")) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 2) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 4) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 4) (.int (-1)))))) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1))))))) (.app2 .mul (.pow (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.var "m"),
    .ne (.app2 .root (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201068
  description := "RUBI 1.1.3.2 #91"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:91" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#91"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #33 -/
def rule44 : CRule where
  id := "integration.rubi_1_1_3_2_r33"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["m", "a", "b", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201071
  description := "RUBI 1.1.3.2 #33"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#33"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #99 -/
def rule50 : CRule where
  id := "integration.rubi_1_1_3_2_r99"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 4)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "x") (.int 4)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201077
  description := "RUBI 1.1.3.2 #99"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:99" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#99"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 1.1.3.2 #95 -/
def rule95 : CRule where
  id := "integration.release4173_1_1_3_2_r95"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:95"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.fn "k" (.args [(.var "p")]))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.fn "k" (.args [(.var "p")])) (.int 0),
    .or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201120
  description := "Rubi 4.17.3.0 1.1.3.2 #95"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#95"

/-- The heads `rule95` uses, with their registered meanings. -/
noncomputable def rule95.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- Rubi 4.17.3.0 1.1.3.2 #96 -/
def rule96 : CRule where
  id := "integration.release4173_1_1_3_2_r96"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:96"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.app2 .mul (.var "a1") (.var "a2")) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.fn "k" (.args [(.var "p")]))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1)))))) (.int (-1)))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.fn "k" (.args [(.var "p")])) (.int 0),
    .or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201121
  description := "Rubi 4.17.3.0 1.1.3.2 #96"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#96"

/-- The heads `rule96` uses, with their registered meanings. -/
noncomputable def rule96.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.2 #84 -/
def rule109 : CRule where
  id := "integration.rubi_1_1_3_2_r84"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:84"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.int (.app2 .mul (.var "n") (.var "q")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201132
  description := "RUBI 1.1.3.2 #84"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:84" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#84"

/-- The heads `rule109` uses, with their registered meanings. -/
noncomputable def rule109.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #110 -/
def rule110 : CRule where
  id := "integration.rubi_1_1_3_2_r110"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:110"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p")))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201133
  description := "RUBI 1.1.3.2 #110"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:110" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#110"

/-- The heads `rule110` uses, with their registered meanings. -/
noncomputable def rule110.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.2 #85 -/
def rule111 : CRule where
  id := "integration.rubi_1_1_3_2_r85"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:85"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "c", "q", "n", "p"]
  conditions := [.nrat (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201134
  description := "RUBI 1.1.3.2 #85"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:85" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#85"

/-- The heads `rule111` uses, with their registered meanings. -/
noncomputable def rule111.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #86 -/
def rule112 : CRule where
  id := "integration.rubi_1_1_3_2_r86"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:86"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n", "p"]
  conditions := [.eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201135
  description := "RUBI 1.1.3.2 #86"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:86" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#86"

/-- The heads `rule112` uses, with their registered meanings. -/
noncomputable def rule112.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.2 #107 -/
def listRule107 : CRule where
  id := "integration.rubi_1_1_3_2_r107"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:107"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.var "a") (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))))) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.fn "k" (.args [(.var "p")]))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.int (-1)))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.fn "k" (.args [(.var "p")])) (.int 0),
    .or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201139
  description := "RUBI 1.1.3.2 #107"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:107" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#107"

/-- The heads `listRule107` uses, with their registered meanings. -/
noncomputable def listRule107.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 1.1.3.2 #108 -/
def listRule108 : CRule where
  id := "integration.rubi_1_1_3_2_r108"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:108"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.app2 .mul (.var "a1") (.var "a2")) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "p")])) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.pow (.var "x") (.fn "k" (.args [(.var "p")]))))) (.app2 .add (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1))))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "p")])) (.int (-1)))))) (.int (-1)))))]
  independent := ["m", "a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.fn "k" (.args [(.var "p")])) (.int 0),
    .or (.nrat (.var "p")) (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201140
  description := "RUBI 1.1.3.2 #108"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:108" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#108"

/-- The heads `listRule108` uses, with their registered meanings. -/
noncomputable def listRule108.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end

end OSR.Rubi.S1_1_3_2
