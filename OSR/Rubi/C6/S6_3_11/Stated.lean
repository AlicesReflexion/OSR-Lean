module

public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.11: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_3_11

section
open OSR OSR.Calculus

abbrev tanh := Expr.app1 .tanh

abbrev coth := Expr.app1 .coth

/-- Rubi 6.3.11, release cell 1. -/
def rule1 : CRule where
  id := "integration.release4173_6_3_11_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m:1"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (tanh (Toolkit.Statements.lp44HyperRules_add (.var "c") (Toolkit.Statements.lp44HyperRules_mul (.var "d") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_pow (.var "x") (Toolkit.Statements.lp44HyperRules_add (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))) (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (.int (1))))) (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (tanh (Toolkit.Statements.lp44HyperRules_add (.var "c") (Toolkit.Statements.lp44HyperRules_mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))), .gt (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6014
  description := "Rubi 6.3.11 cell 1 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp44HyperRules_revision, locator := "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#1", license := some "MIT"}]}

/-- Rubi 6.3.11, release cell 2. -/
def rule2 : CRule where
  id := "integration.release4173_6_3_11_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m:2"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (coth (Toolkit.Statements.lp44HyperRules_add (.var "c") (Toolkit.Statements.lp44HyperRules_mul (.var "d") (Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n"))))))) (.var "p"))
  result := (Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.Statements.lp44HyperRules_mul (Toolkit.Statements.lp44HyperRules_pow (.var "x") (Toolkit.Statements.lp44HyperRules_add (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))) (Toolkit.Statements.lp44HyperRules_mul (.int (-1)) (.int (1))))) (Toolkit.Statements.lp44HyperRules_pow (Toolkit.Statements.lp44HyperRules_add (.var "a") (Toolkit.Statements.lp44HyperRules_mul (.var "b") (coth (Toolkit.Statements.lp44HyperRules_add (.var "c") (Toolkit.Statements.lp44HyperRules_mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1",(Toolkit.Statements.lp44HyperRules_pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.int (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))), .gt (Toolkit.Statements.lp44HyperRules_mul (.int (1)) (Toolkit.Statements.lp44HyperRules_pow (.var "n") (.int (-1)))) (.int (0)), .int (.var "p")]
  priority := 6015
  description := "Rubi 6.3.11 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.Statements.lp44HyperRules_revision, locator := "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#2", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 6.3.11 #11 -/
def rule11 : CRule where
  id := "integration.rubi_6_3_11_r11"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.var "x") (.var "m"))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9812
  description := "RUBI 6.3.11 #11"
  provenance := Toolkit.Statements.Helpers.integrationRec123_migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:11" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#11"

/-- RUBI 6.3.11 #12 -/
def rule12 : CRule where
  id := "integration.rubi_6_3_11_r12"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int 2)))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.var "x") (.var "m"))),
    ("I2", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "m", "n"]
  conditions := [.ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9813
  description := "RUBI 6.3.11 #12"
  provenance := Toolkit.Statements.Helpers.integrationRec123_migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:12" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#12"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.3.11 #9 -/
def rule9 : CRule where
  id := "integration.rubi_6_3_11_r9"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .int (.var "p"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206728
  description := "RUBI 6.3.11 #9"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:9" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#9"

/-- RUBI 6.3.11 #10 -/
def rule10 : CRule where
  id := "integration.rubi_6_3_11_r10"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .int (.var "p"),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206729
  description := "RUBI 6.3.11 #10"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:10" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#10"

/-- RUBI 6.3.11 #19 -/
def rule19 : CRule where
  id := "integration.rubi_6_3_11_r19"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["m", "a", "b", "n", "p", "q"]
  conditions := [.rat (.var "m"),
    .int (.var "n"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.var "q") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206738
  description := "RUBI 6.3.11 #19"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:19" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#19"

/-- RUBI 6.3.11 #20 -/
def rule20 : CRule where
  id := "integration.rubi_6_3_11_r20"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["m", "a", "b", "n", "p", "q"]
  conditions := [.rat (.var "m"),
    .int (.var "n"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.var "q") (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206739
  description := "RUBI 6.3.11 #20"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:20" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#20"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 6.3.11 #5 -/
def rule5 : CRule where
  id := "integration.rubi_6_3_11_r5"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206724
  description := "RUBI 6.3.11 #5"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:5" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#5"

/-- RUBI 6.3.11 #6 -/
def rule6 : CRule where
  id := "integration.rubi_6_3_11_r6"; legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["a", "b", "c", "d", "u0", "u1", "n", "p"]
  conditions := [.or (.ne (.var "u0") (.int 0)) (.ne (.var "u1") (.int 1)),
    .ne (.var "u1") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206725
  description := "RUBI 6.3.11 #6"
  provenance := migrated "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:6" "6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p.m#6"

end

end OSR.Rubi.S6_3_11
