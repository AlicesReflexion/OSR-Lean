module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_4

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.4 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_2_4_4_r1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.var "p"))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.var "p"),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .ne (.var "m") (.int 0),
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
  priority := 203038
  description := "RUBI 1.2.4.4 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#1"

/-- RUBI 1.2.4.4 #2 -/
def rule2 : CRule where
  id := "integration.rubi_1_2_4_4_r2"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.var "m"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .ge (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203039
  description := "RUBI 1.2.4.4 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:2" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#2"

/-- RUBI 1.2.4.4 #11 -/
def rule3 : CRule where
  id := "integration.rubi_1_2_4_4_r11"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.var "m"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .rat (.var "m"),
    .rat (.var "p"),
    .rat (.var "q"),
    .gt (.var "p") (.int 0),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.app2 .add (.var "q") (.var "r")),
    .gt (.app2 .add (.var "q") (.var "r")) (.int 0),
    .ge (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203040
  description := "RUBI 1.2.4.4 #11"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#11"

/-- RUBI 1.2.4.4 #3 -/
def rule4 : CRule where
  id := "integration.rubi_1_2_4_4_r3"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "A")) (.var "c")))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.int (-1)) (.var "n"))) (.var "q")) (.int 1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "A")) (.var "c")))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .rat (.var "m"),
    .rat (.var "q"),
    .gt (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203041
  description := "RUBI 1.2.4.4 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#3"

/-- RUBI 1.2.4.4 #12 -/
def rule5 : CRule where
  id := "integration.rubi_1_2_4_4_r12"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.var "r")))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "B")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.var "r"))))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.var "r")))) (.var "q")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["m", "A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .rat (.var "m"),
    .rat (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.app2 .add (.var "q") (.var "r")),
    .gt (.app2 .add (.var "q") (.var "r")) (.int 0),
    .gt (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203042
  description := "RUBI 1.2.4.4 #12"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#12"

/-- RUBI 1.2.4.4 #4 -/
def rule6 : CRule where
  id := "integration.rubi_1_2_4_4_r4"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.var "p")) (.app2 .mul (.app2 .mul (.var "A") (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.var "p"))) (.int 1))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "B")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.var "p"))) (.int 1)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "p") (.int 0),
    .rat (.var "m"),
    .rat (.var "q"),
    .gt (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .add (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203043
  description := "RUBI 1.2.4.4 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#4"

/-- RUBI 1.2.4.4 #13 -/
def rule7 : CRule where
  id := "integration.rubi_1_2_4_4_r13"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.var "p"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1)) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))))) (.int 1)) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.var "p"))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["m", "A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .rat (.var "m"),
    .rat (.var "q"),
    .gt (.var "p") (.int 0),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.app2 .add (.var "q") (.var "r")),
    .gt (.app2 .add (.var "q") (.var "r")) (.int 0),
    .gt (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.app2 .add (.var "q") (.var "r")),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203044
  description := "RUBI 1.2.4.4 #13"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#13"

/-- RUBI 1.2.4.4 #5 -/
def rule8 : CRule where
  id := "integration.rubi_1_2_4_4_r5"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "q"))) (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "A")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "B"))) (.var "c")) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "B")))) (.var "c")) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .rat (.var "m"),
    .rat (.var "q"),
    .gt (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203045
  description := "RUBI 1.2.4.4 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#5"

/-- RUBI 1.2.4.4 #14 -/
def rule9 : CRule where
  id := "integration.rubi_1_2_4_4_r14"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "q"))) (.int 1)))) (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.var "B") (.var "c")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.var "c")) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["m", "A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .rat (.var "m"),
    .rat (.var "q"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.app2 .add (.var "q") (.var "r")),
    .gt (.app2 .add (.var "q") (.var "r")) (.int 0),
    .gt (.app2 .add (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203046
  description := "RUBI 1.2.4.4 #14"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#14"

/-- RUBI 1.2.4.4 #6 -/
def rule10 : CRule where
  id := "integration.rubi_1_2_4_4_r6"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.int (-1)) (.var "n"))) (.var "q")) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .rat (.var "m"),
    .rat (.var "q"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203047
  description := "RUBI 1.2.4.4 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#6"

/-- RUBI 1.2.4.4 #15 -/
def rule11 : CRule where
  id := "integration.rubi_1_2_4_4_r15"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.var "r")))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.var "r")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.var "r")))) (.var "q")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  independent := ["m", "A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .rat (.var "m"),
    .rat (.var "p"),
    .rat (.var "q"),
    .ge (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.app2 .add (.var "q") (.var "r")),
    .gt (.app2 .add (.var "q") (.var "r")) (.int 0),
    .ge (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203048
  description := "RUBI 1.2.4.4 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#15"

/-- RUBI 1.2.4.4 #7 -/
def rule12 : CRule where
  id := "integration.rubi_1_2_4_4_r7"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "q"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  independent := ["m", "A", "B", "r", "a", "q", "b", "n", "c", "j", "p"]
  conditions := [.eq (.var "r") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .nint (.var "p"),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .rat (.var "m"),
    .rat (.var "p"),
    .rat (.var "q"),
    .or (.ge (.var "p") (.int (-1))) (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)),
    .or (.gt (.int 0) (.var "p")) (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)),
    .ge (.app2 .mul (.int (-1)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203049
  description := "RUBI 1.2.4.4 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#7"

/-- RUBI 1.2.4.4 #16 -/
def rule13 : CRule where
  id := "integration.rubi_1_2_4_4_r16"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "r"))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "j")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "q"))) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "c")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.pow (.var "x") (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  independent := ["m", "A", "B", "r", "a", "q", "c", "j", "p"]
  conditions := [.nint (.var "p"),
    .rat (.var "m"),
    .rat (.var "p"),
    .rat (.var "q"),
    .eq (.var "j") (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "q") (.var "r"))) (.app2 .mul (.int (-1)) (.var "q"))),
    .int (.app2 .add (.var "q") (.var "r")),
    .gt (.app2 .add (.var "q") (.var "r")) (.int 0),
    .or (.ge (.var "p") (.int (-1))) (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)),
    .or (.gt (.int 0) (.var "p")) (.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.app2 .mul (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q"))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)),
    .ge (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "q") (.var "r")) (.app2 .mul (.int (-1)) (.var "q")))) (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "p") (.var "q"))) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "j") (.int 0)]
  priority := 203050
  description := "RUBI 1.2.4.4 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#16"

/-- RUBI 1.2.4.4 #8 -/
def rule14 : CRule where
  id := "integration.rubi_1_2_4_4_r8"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "j"))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "r")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "q") (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "q")) (.pow (.int 2) (.int (-1)))))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.int 2)) (.int (-1)))))]
  independent := ["m", "A", "B", "j", "a", "q", "b", "n", "c", "r"]
  conditions := [.eq (.var "j") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))) (.int 0),
    .or (.eq (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))) (.eq (.var "m") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))),
    .eq (.var "n") (.int 3),
    .eq (.var "q") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203051
  description := "RUBI 1.2.4.4 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#8"

/-- RUBI 1.2.4.4 #9 -/
def rule17 : CRule where
  id := "integration.rubi_1_2_4_4_r9"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.var "q"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "k")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "k")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "j") (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "j") (.var "p")))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))))))) (.var "p"))))]
  independent := ["m", "A", "B", "q", "a", "j", "b", "k", "c", "n", "p"]
  conditions := [.eq (.var "q") (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))),
    .eq (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.app2 .mul (.int (-1)) (.var "j"))),
    .nint (.var "p"),
    .gt (.app2 .add (.var "k") (.app2 .mul (.int (-1)) (.var "j"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "j") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "k") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203052
  description := "RUBI 1.2.4.4 #9"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:9" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.4.4 #10 -/
def rule18 : CRule where
  id := "integration.rubi_1_2_4_4_r10"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "j"))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "q"))) (.app2 .mul (.var "b") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "q"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "A", "B", "j", "a", "q", "b", "n", "c", "r", "p"]
  conditions := [.eq (.var "j") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q"))),
    .eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q"))),
    .or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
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
  priority := 203053
  description := "RUBI 1.2.4.4 #10"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p:10" "1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.4 (f x)^m (d+e x^(n-q)) (a x^q+b x^n+c x^(2 n-q))^p.m#10"

end

end OSR.Rubi.S1_2_4_4
