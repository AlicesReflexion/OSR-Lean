module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_3

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.3 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_2_4_3_r1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "q"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.var "p"))))]
  independent := ["A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.var "p"),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203030
  description := "RUBI 1.2.4.3 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#1"

/-- RUBI 1.2.4.3 #2 -/
def rule5 : CRule where
  id := "integration.rubi_1_2_4_3_r2"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "j")))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.int 2))) (.int (-1)))))]
  independent := ["A", "B", "j", "a", "q", "b", "n", "c", "r"]
  conditions := [.eq (.var "j") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .eq (.var "n") (.int 3),
    .eq (.var "q") (.int 2),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203031
  description := "RUBI 1.2.4.3 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#2"

/-- RUBI 1.2.4.3 #3 -/
def rule6 : CRule where
  id := "integration.rubi_1_2_4_3_r3"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.var "p")) (.app2 .mul (.app2 .mul (.var "A") (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "c")) (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "q")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "c")) (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.var "p"))) (.int 1)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203032
  description := "RUBI 1.2.4.3 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#3"

/-- RUBI 1.2.4.3 #7 -/
def rule7 : CRule where
  id := "integration.rubi_1_2_4_3_r7"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "q")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .ne (.app2 .add (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203033
  description := "RUBI 1.2.4.3 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#7"

/-- RUBI 1.2.4.3 #4 -/
def rule8 : CRule where
  id := "integration.rubi_1_2_4_3_r4"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .mul (.int (-1)) (.var "q")) (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "A")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "B"))) (.var "c")) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "B")))) (.var "c")) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203034
  description := "RUBI 1.2.4.3 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#4"

/-- RUBI 1.2.4.3 #8 -/
def rule9 : CRule where
  id := "integration.rubi_1_2_4_3_r8"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .mul (.int (-1)) (.var "q")) (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int 2)) (.var "a")) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int 2)) (.var "a")) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c")) (.app2 .add (.app2 .add (.app2 .mul (.var "p") (.var "q")) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203035
  description := "RUBI 1.2.4.3 #8"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#8"

/-- RUBI 1.2.4.3 #5 -/
def rule11 : CRule where
  id := "integration.rubi_1_2_4_3_r5"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "j")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  independent := ["A", "B", "j", "a", "q", "b", "n", "c", "r", "p"]
  conditions := [.eq (.var "j") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203036
  description := "RUBI 1.2.4.3 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#5"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.3 #6 -/
def rule12 : CRule where
  id := "integration.rubi_1_2_4_3_r6"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "j")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "q"))) (.app2 .mul (.var "b") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["A", "B", "u0", "u1", "j", "a", "q", "b", "n", "c", "r", "p"]
  conditions := [.eq (.var "j") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203037
  description := "RUBI 1.2.4.3 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.3 (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#6"

end

end OSR.Rubi.S1_2_4_3
