module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_4_3

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.1.4.3 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_1_4_3_r1"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "k")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "k") (.pow (.var "n") (.int (-1))))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "j", "b", "k", "p", "c", "d", "n", "q"]
  conditions := [.nint (.var "p"),
    .ne (.var "k") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.var "k") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.pow (.var "n") (.int 2)) (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201450
  description := "RUBI 1.1.4.3 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:1" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#1"

/-- RUBI 1.1.4.3 #3 -/
def rule3 : CRule where
  id := "integration.rubi_1_1_4_3_r3"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "jn")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1))))
  independent := ["e", "m", "a", "j", "b", "jn", "p", "c", "d", "n"]
  conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
    .nint (.var "p"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1)))) (.int 0),
    .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "jn") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201452
  description := "RUBI 1.1.4.3 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:3" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#3"

/-- RUBI 1.1.4.3 #4 -/
def rule4 : CRule where
  id := "integration.rubi_1_1_4_3_r4"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "jn")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "j"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["e", "m", "a", "j", "b", "jn", "p", "c", "d", "n"]
  conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
    .nint (.var "p"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "j") (.int 0),
    .ge (.var "m") (.var "j"),
    .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "jn") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201453
  description := "RUBI 1.1.4.3 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:4" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#4"

/-- RUBI 1.1.4.3 #5 -/
def rule5 : CRule where
  id := "integration.rubi_1_1_4_3_r5"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "jn")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.var "p"))))]
  independent := ["e", "m", "a", "j", "b", "jn", "p", "c", "d", "n"]
  conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
    .nint (.var "p"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "n") (.int 0),
    .or (.gt (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p")))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.gt (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p")))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))),
    .or (.gt (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p")))) (.gt (.int 0) (.var "p")),
    .or (.gt (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p")))) (.gt (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.var "m")),
    .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
    .or (.gt (.var "e") (.int 0)) (.int (.var "n")),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.var "j") (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "jn") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 201454
  description := "RUBI 1.1.4.3 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:5" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#5"

/-- RUBI 1.1.4.3 #6 -/
def rule6 : CRule where
  id := "integration.rubi_1_1_4_3_r6"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "jn")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.app2 .add (.var "j") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "j"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "j") (.var "n"))))) (.var "p"))))]
  independent := ["e", "m", "a", "j", "b", "jn", "p", "c", "d", "n"]
  conditions := [.eq (.var "jn") (.app2 .add (.var "j") (.var "n")),
    .nint (.var "p"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.var "p") (.app2 .add (.var "j") (.var "n")))) (.int 1)) (.int 0),
    .or (.gt (.var "e") (.int 0)) (.int (.var "j")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "jn") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 201455
  description := "RUBI 1.1.4.3 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:6" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#6"

/-- RUBI 1.1.4.3 #7 -/
def rule7 : CRule where
  id := "integration.rubi_1_1_4_3_r7"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "k")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.var "j") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))) (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "k") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "a", "j", "b", "k", "p", "c", "d", "n", "q"]
  conditions := [.nint (.var "p"),
    .ne (.var "k") (.var "j"),
    .int (.app2 .mul (.var "j") (.pow (.var "n") (.int (-1)))),
    .int (.app2 .mul (.var "k") (.pow (.var "n") (.int (-1)))),
    .ne (.var "m") (.int (-1)),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 201456
  description := "RUBI 1.1.4.3 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q:7" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.3 (e x)^m (a x^j+b x^k)^p (c+d x^n)^q.m#7"

end

end OSR.Rubi.S1_1_4_3
