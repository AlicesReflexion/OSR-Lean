module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.4 #85 -/
def rule53 : CRule where
  id := "integration.rubi_1_1_3_4_r85"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:85"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "a"), (.var "b")])) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.fn "s" (.args [(.var "a"), (.var "b")]))) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.fn "s" (.args [(.var "a"), (.var "b")])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201243
  description := "RUBI 1.1.3.4 #85"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:85" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#85"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := []

/-- RUBI 1.1.3.4 #68 -/
def rule76 : CRule where
  id := "integration.rubi_1_1_3_4_r68"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:68"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n", "p", "c", "d", "q"]
  conditions := [.eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201264
  description := "RUBI 1.1.3.4 #68"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:68" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#68"

/-- The heads `rule76` uses, with their registered meanings. -/
noncomputable def rule76.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_1_3_4
