module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.1.2 (a+b x)^m (c+d x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_1_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.2 #34 -/
def rule35 : CRule where
  id := "integration.rubi_1_1_1_2_r34"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:34"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200071
  description := "RUBI 1.1.1.2 #34"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:34" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#34"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.2 #35 -/
def rule36 : CRule where
  id := "integration.rubi_1_1_1_2_r35"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:35"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200072
  description := "RUBI 1.1.1.2 #35"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:35" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#35"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.2 #36 -/
def rule37 : CRule where
  id := "integration.rubi_1_1_1_2_r36"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200073
  description := "RUBI 1.1.1.2 #36"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:36" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#36"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.2 #37 -/
def rule38 : CRule where
  id := "integration.rubi_1_1_1_2_r37"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))),
    ("I2", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))),
    .ne (.fn "k" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200074
  description := "RUBI 1.1.1.2 #37"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:37" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#37"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.2 #24 -/
def listRule24 : CRule where
  id := "integration.rubi_1_1_1_2_r24"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))) (.var "m")))]
  independent := ["a", "b", "m", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .gt (.int 0) (.var "m"),
    .ge (.fn "k" (.args [(.var "m")])) (.int 3),
    .ge (.int 4) (.fn "k" (.args [(.var "m")])),
    .ne (.fn "k" (.args [(.var "m")])) (.int 0),
    .or (.nrat (.var "m")) (.eq (.fn "k" (.args [(.var "m")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 200100
  description := "RUBI 1.1.1.2 #24"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:24" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#24"

/-- The heads `listRule24` uses, with their registered meanings. -/
noncomputable def listRule24.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end

end OSR.Rubi.S1_1_1_2
