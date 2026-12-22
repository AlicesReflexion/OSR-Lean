module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrinomialProducts
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_1_2_r35 with non-degeneracy conditions (numerically checked) -/
def listRule35_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r35_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "p")) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)]
  priority := 18334
  description := "RUBI 1.2.1.2 #35"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#35"

def listRule41_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r41_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3250
  description := "RUBI 1.2.1.2 #41"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:41" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#41"

/-- rubi_1_2_1_2_r39 with NeQ[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0]; NeQ[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def listRule39_nondegenerate_superseded : CRule where
  id := "integration.rubi_1_2_1_2_r39_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9022
  description := "rubi_1_2_1_2_r39 with NeQ[Multiply[e, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0]; NeQ[Multiply[Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#39"

/-- rubi_1_2_1_2_r44 with NeQ[Multiply[c, Add[m, Multiply[2, p], 1]], 0] (numerically checked) -/
def listRule44_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r44_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0)]
  priority := 9081
  description := "rubi_1_2_1_2_r44 with NeQ[Multiply[c, Add[m, Multiply[2, p], 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:44" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#44"

/-- rubi_1_2_1_2_r45 with NeQ[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 0] (numerically checked) -/
def listRule45_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r45_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)]
  priority := 9094
  description := "rubi_1_2_1_2_r45 with NeQ[Multiply[Add[m, p, 1], Add[Multiply[2, c, d], Multiply[-1, b, e]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:45" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#45"

/-- rubi_1_2_1_2_r43 with NeQ[Multiply[c, Add[m, Multiply[2, p], 1]], 0] (numerically checked) -/
def listRule43_nondegenerate : CRule where
  id := "integration.rubi_1_2_1_2_r43_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.var "p")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0)]
  priority := 9110
  description := "rubi_1_2_1_2_r43 with NeQ[Multiply[c, Add[m, Multiply[2, p], 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:43" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#43"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem listRule35_nondegenerate_real : listRule35_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule35_nondegenerate.conditions listRule35_nondegenerate.body
    listRule35_nondegenerate.result listRule35_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule35_nondegenerate])
  have hr1 : ((env "c" * (env "d") ^ 2) + ((((-1) * env "b") * env "d") * env "e")) +
      (env "a" * (env "e") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule35_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn4 : (env "m" + env "p") + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [listRule35_nondegenerate])
  have hc6 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [listRule35_nondegenerate])
  have hn6_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc6
  have hn6_1 : (env "m" + env "p") + 1 ≠ 0 := by
    have h := hc6
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule35_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule35_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb2 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule35_nondegenerate])
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      rw [← (intValue?_eq _ _).1 hkk]
      simp [Cond.Holds, Defined, eval, Interp.real] at h
      linarith
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) listRule35_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [listRule35_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, emm2, emmk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule35_nondegenerate, Defined, eval, recEnv, Interp.real, hkk, emm1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn4 hn6_0 hn6_1 ⊢
    tauto
  · simp only [listRule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, emm2, emmk1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (listRule35_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule35_nondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k)) *
            ((env "e" * ((env "m" + env "p") + 1)))⁻¹) +
            ((((-1) * env "c") * env "p") * (((env "e") ^ 2 * ((env "m" + env "p") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [listRule35_nondegenerate, eval, recEnv, Interp.real, hkk, emm1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) listRule35_nondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [listRule35_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * ((env "m" + env "p") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn4
    have hn6_1c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn6_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-Pk*((k : ℤ) : ℝ)) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-env "d"*Pk*Pm*((k : ℤ) : ℝ) - env "e"*Pk*Pm*t*((k : ℤ) : ℝ)) * hr1

set_option maxHeartbeats 1000000 in
theorem listRule35_nondegenerate_complex : listRule35_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule35_nondegenerate.conditions listRule35_nondegenerate.body
    listRule35_nondegenerate.result listRule35_nondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule35_nondegenerate])
  have hr1 : ((env "c" * (env "d") ^ 2) + ((((-1) * env "b") * env "d") * env "e")) +
      (env "a" * (env "e") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule35_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn4 : (env "m" + env "p") + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [listRule35_nondegenerate])
  have hc6 :=
      hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0)) (by simp [listRule35_nondegenerate])
  have hn6_0 : env "e" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc6
  have hn6_1 : (env "m" + env "p") + 1 ≠ 0 := by
    have h := hc6
    simp [Cond.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule35_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule35_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb2 : 0 < k := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [listRule35_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, (intValue?_eq _ _).1 hkk, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((k : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) listRule35_nondegenerate.body →
      (m < 0 → (env "d" + (env "e" * w)) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [listRule35_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, emm2, emmk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule35_nondegenerate, Defined, eval, recEnv, Interp.complex, hkk, emm1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn4 hn6_0 hn6_1 ⊢
    tauto
  · simp only [listRule35_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "d" + (env "e" * t))) ^ (m + 2) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1)) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, emm2, emmk1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (listRule35_nondegenerate.integrals.map (·.1)) Φ
        "x" w) listRule35_nondegenerate.result) =
            fun w => ((((env "d" + (env "e" * w))) ^ (m + 1) *
            (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (k)) *
            ((env "e" * ((env "m" + env "p") + 1)))⁻¹) +
            ((((-1) * env "c") * env "p") * (((env "e") ^ 2 * ((env "m" + env "p") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [listRule35_nondegenerate, eval, recEnv, Interp.complex, hkk, emm1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) listRule35_nondegenerate.body =
        ((env "d" + (env "e" * t))) ^ (m) *
        (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k) := by
      simp [listRule35_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "e")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k) _ (hdzk (k) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t (((env "e" * ((env "m" + env "p") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn4
    have hn6_1c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq _ _).1 hkm, ← (intValue?_eq _ _).1 hkk]; exact hn6_1
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · subst hm0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        have hden : ((k : ℤ) : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
        rw [div_eq_iff hden]
        linear_combination (-Pk*((k : ℤ) : ℂ)) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb2 (by omega)
      · have hdmm : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" + (env "e" * t))) ^ m = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" + (env "e" * t))) ^ (m + 1) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" + (env "e" * t))) ^ (m + 2) = ((env "d" + (env "e" * t))) ^ (m - 1) *
            ((env "d" + (env "e" * t))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "d" + (env "e" * t))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ k =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k]
        generalize ((env "d" + (env "e" * t))) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (k - 1) = Pk
        field_simp
        linear_combination (-env "d"*Pk*Pm*((k : ℤ) : ℂ) - env "e"*Pk*Pm*t*((k : ℤ) : ℂ)) * hr1

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI listRule41_nondegenerate: explicit term by the symbolic derivative. -/
theorem listRule41_nondegenerate_real : listRule41_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" listRule41_nondegenerate.conditions listRule41_nondegenerate.body listRule41_nondegenerate.result listRule41_nondegenerate.integrals
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) := by simpa using Interp.toInt?_cast Interp.real (-1)
  have hm2 : Interp.real.toInt? (-2 : ℝ) = some (-2) := by simpa using Interp.toInt?_cast Interp.real (-2)
  have h2 : Interp.real.toInt? (2 : ℝ) = some 2 := by simpa using Interp.toInt?_cast Interp.real 2
  have hm11 : Interp.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.real.toInt? (1 : ℝ) = some 1 := by simpa using Interp.toInt?_cast Interp.real 1
  have hn3 : Interp.real.toInt? (3 : ℝ) = some 3 := by simpa using Interp.toInt?_cast Interp.real 3
  have hn21 : Interp.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : Interp.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using Interp.toInt?_cast Interp.real 0
  have dln : ∀ z : ℝ, Interp.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, Interp.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, Interp.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, Interp.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (listRule41_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [listRule41_nondegenerate, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℝ) := (Interp.real.toInt?_eq _ _).1 hkm
  have hom1 : Interp.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.real.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.real.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.real.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.real.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : Interp.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [listRule41_nondegenerate, Defined, eval, hkp, h2] at h0
  have hep : env "p" = (kp : ℝ) := (Interp.real.toInt?_eq _ _).1 hkp
  have hop1 : Interp.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : Interp.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : Interp.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : Interp.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : Interp.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : Interp.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : Interp.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : Interp.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : Interp.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : Interp.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : Interp.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : Interp.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : Interp.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : Interp.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : Interp.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : Interp.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : Interp.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : Interp.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : Interp.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : Interp.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : Interp.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : Interp.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : Interp.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : Interp.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : Interp.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : Interp.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : Interp.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : Interp.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : Interp.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : Interp.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (Interp.real.toInt?_eq _ _).2 (by rw [(Interp.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp1gt : kp < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "p")) (by simp [listRule41_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, hep] at h
    exact_mod_cast h
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [listRule41_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [listRule41_nondegenerate, Defined, eval, h2, hem, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule41_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule41_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc1
  have hc5 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule41_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc5
  try simp only [hep] at hc0 hc1 hc5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc5, hep]
  · simp [eval, Ok, Expr.varList, hm1, h2, hc5, hem, hqm1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc5, hem, hqm1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.real, listRule41_nondegenerate, eval, Ok, Expr.varList, h2, hem, hqm3, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [listRule41_nondegenerate, Defined, eval, h2, hem, hqm3, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [listRule41_nondegenerate, eval, d, hm1, h2, hm11, hn21, hem, hwm11, hqm1, hqm3, hep, hqp2, Interp.toInt?_cast]
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqpm30 : (kp : ℝ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℝ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    have hz0 : ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ (kp + 1) = ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ (kp) * ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing (((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) (kp) 1 hz0
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ (kp) = P0
    have hz1 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km + -2 := by
      exact Or.inr (by omega)
    try rw [show (env "d" + (env "e" * t)) ^ (km + -1) = (env "d" + (env "e" * t)) ^ (km + -2) * (env "d" + (env "e" * t)) ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing ((env "d" + (env "e" * t))) (km + -2) 1 hz1
      rwa [show km + -2 + ((1 : ℕ) : ℤ) = km + -1 by push_cast; ring] at this]
    try rw [show (env "d" + (env "e" * t)) ^ (km) = (env "d" + (env "e" * t)) ^ (km + -2) * (env "d" + (env "e" * t)) ^ 2 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing ((env "d" + (env "e" * t))) (km + -2) 2 hz1
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km + -2) = P1
    try casesm* _ ∧ _
    linear_combination (norm := skip) ((P0 * P1) / env "c") * hc1; field_simp; ring1

set_option maxHeartbeats 1000000 in
/-- RUBI listRule41_nondegenerate: explicit term by the symbolic derivative. -/
theorem listRule41_nondegenerate_complex : listRule41_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" listRule41_nondegenerate.conditions listRule41_nondegenerate.body listRule41_nondegenerate.result listRule41_nondegenerate.integrals
  have hm1 : Interp.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Interp.toInt?_cast Interp.complex (-1)
  have hm2 : Interp.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using Interp.toInt?_cast Interp.complex (-2)
  have h2 : Interp.complex.toInt? (2 : ℂ) = some 2 := by simpa using Interp.toInt?_cast Interp.complex 2
  have hm11 : Interp.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : Interp.complex.toInt? (1 : ℂ) = some 1 := by simpa using Interp.toInt?_cast Interp.complex 1
  have hn3 : Interp.complex.toInt? (3 : ℂ) = some 3 := by simpa using Interp.toInt?_cast Interp.complex 3
  have hn21 : Interp.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : Interp.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : Interp.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : Interp.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using Interp.toInt?_cast Interp.complex 0
  have dln : ∀ z : ℂ, Interp.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, Interp.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine antiderivRec_open Calc.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (listRule41_nondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.app2 .add (.var "m") (.var "p"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : Interp.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [listRule41_nondegenerate, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkm
  have hom1 : Interp.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : Interp.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : Interp.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : Interp.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : Interp.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : Interp.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : Interp.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : Interp.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : Interp.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : Interp.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : Interp.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : Interp.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : Interp.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : Interp.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : Interp.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : Interp.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : Interp.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : Interp.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : Interp.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : Interp.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : Interp.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : Interp.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : Interp.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : Interp.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : Interp.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : Interp.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : Interp.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : Interp.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : Interp.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : Interp.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : Interp.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [listRule41_nondegenerate, Defined, eval, hkp, h2] at h0
  have hep : env "p" = (kp : ℂ) := (Interp.complex.toInt?_eq _ _).1 hkp
  have hop1 : Interp.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : Interp.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : Interp.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : Interp.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : Interp.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : Interp.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : Interp.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : Interp.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : Interp.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : Interp.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : Interp.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : Interp.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : Interp.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : Interp.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : Interp.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : Interp.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : Interp.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : Interp.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : Interp.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : Interp.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : Interp.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : Interp.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : Interp.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : Interp.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : Interp.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : Interp.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : Interp.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : Interp.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : Interp.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : Interp.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (Interp.complex.toInt?_eq _ _).2 (by rw [(Interp.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp1gt : kp < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "p")) (by simp [listRule41_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, hep, Complex.ext_iff] at h
    exact_mod_cast h
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [listRule41_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, hem, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [listRule41_nondegenerate, Defined, eval, h2, hem, hep, Interp.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [listRule41_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule41_nondegenerate])
  simp [Cond.Holds, Defined, eval, h2] at hc1
  have hc5 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [listRule41_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hc5
  try simp only [hep] at hc0 hc1 hc5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc5, hep]
  · simp [eval, Ok, Expr.varList, hm1, h2, hc5, hem, hqm1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc5, hem, hqm1, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Calc.complex, listRule41_nondegenerate, eval, Ok, Expr.varList, h2, hem, hqm3, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [listRule41_nondegenerate, Defined, eval, h2, hem, hqm3, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [listRule41_nondegenerate, eval, d, hm1, h2, hm11, hn21, hem, hwm11, hqm1, hqm3, hep, hqp2, Interp.toInt?_cast]
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqpm30 : (kp : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try rw [show (km + -1 + -1 : ℤ) = km + -2 by ring]
    have hz0 : ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ (kp + 1) = ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ (kp) * ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing (((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) (kp) 1 hz0
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2))) ^ (kp) = P0
    have hz1 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km + -2 := by
      exact Or.inr (by omega)
    try rw [show (env "d" + (env "e" * t)) ^ (km + -1) = (env "d" + (env "e" * t)) ^ (km + -2) * (env "d" + (env "e" * t)) ^ 1 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing ((env "d" + (env "e" * t))) (km + -2) 1 hz1
      rwa [show km + -2 + ((1 : ℕ) : ℤ) = km + -1 by push_cast; ring] at this]
    try rw [show (env "d" + (env "e" * t)) ^ (km) = (env "d" + (env "e" * t)) ^ (km + -2) * (env "d" + (env "e" * t)) ^ 2 from by
      have := Toolkit.zpow_add_natCast_of_divisionRing ((env "d" + (env "e" * t))) (km + -2) 2 hz1
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km + -2) = P1
    try casesm* _ ∧ _
    linear_combination (norm := skip) ((P0 * P1) / env "c") * hc1; field_simp; ring1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #43** with `c (m + 2 p + 1) ≠ 0` and `m > 1`: the derivative identity is `(m - 1)` times the converted condition. -/
theorem rubi1212r43Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule43_nondegenerate.conditions listRule43_nondegenerate.body listRule43_nondegenerate.result listRule43_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "c" * (env "m" + 2 * env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0)) (by simp [listRule43_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcnd : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule43_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [listRule43_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule43_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule43_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [hm] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule43_nondegenerate.body →
      (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule43_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule43_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', hkp, Toolkit.toInt_two]
    exact ⟨fun h' => absurd h' (by omega), h⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule43_nondegenerate, Defined, eval, recEnv, e1, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩
  · simp only [listRule43_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, e1, e1', hkp, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) listRule43_nondegenerate.body = (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule43_nondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    set u := (env "c" * (env "m" + 2 * env "p" + 1))⁻¹ with hu_def
    have hU : (env "c" * (env "m" + 2 * env "p" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (listRule43_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule43_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k - 1) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * u + (env "m" + env "p") * (2 * env "c" * env "d" + -1 * env "b" * env "e") * u * Φ "I1" w := by
      funext w
      simp [listRule43_nondegenerate, eval, recEnv, e1, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id]) | (funext w; ring)
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (Or.inr (by omega))) hlin).const_mul (env "e")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2, Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hm, hp] at hU ⊢
    push_cast
    linear_combination (Z * Y) * ((env "d" + env "e" * t) ^ 2 * hU + u * ((k : 𝕜) - 1) * hcnd)

theorem listRule43_nondegenerate_real : listRule43_nondegenerate.Holds .real :=
  rubi1212r43Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule43_nondegenerate_complex : listRule43_nondegenerate.Holds .complex :=
  rubi1212r43Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.2.1.2 #44** with `c (m + 2 p + 1) ≠ 0` and `m > 1`: the derivative identity is `(m - 1)` times the converted condition. -/
theorem rubi1212r44Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule44_nondegenerate.conditions listRule44_nondegenerate.body listRule44_nondegenerate.result listRule44_nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "c" * (env "m" + 2 * env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0)) (by simp [listRule44_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcnd : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule44_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hg := hc (.gt (.var "m") (.int 1)) (by simp [listRule44_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule44_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule44_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk1 : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [hm] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule44_nondegenerate.body →
      (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule44_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule44_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', hkp, Toolkit.toInt_two]
    exact ⟨fun h' => absurd h' (by omega), h⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule44_nondegenerate, Defined, eval, recEnv, e1, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩
  · simp only [listRule44_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k - 1) * (env "a" + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, e1, e1', hkp, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) listRule44_nondegenerate.body = (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [listRule44_nondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    set u := (env "c" * (env "m" + 2 * env "p" + 1))⁻¹ with hu_def
    have hU : (env "c" * (env "m" + 2 * env "p" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (listRule44_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule44_nondegenerate.result) =
        fun w => env "e" * (env "d" + env "e" * w) ^ (k - 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) * u + 2 * env "c" * env "d" * (env "m" + env "p") * u * Φ "I1" w := by
      funext w
      simp [listRule44_nondegenerate, eval, recEnv, e1, e1', e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hA1 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => (env "a" + env "c" * w ^ 2)) (env "c" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "c")).const_add (env "a")
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id]) | (funext w; ring)
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (Or.inr (by omega))) hlin).const_mul (env "e")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hZ1 : (env "d" + env "e" * t) ^ (k - 1) = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hZ2 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 2) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hZ1, hZ2, Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "d" + env "e" * t) ^ (k - 2) = Z
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hm, hp] at hU ⊢
    push_cast
    linear_combination (Z * Y) * ((env "d" + env "e" * t) ^ 2 * hU + u * ((k : 𝕜) - 1) * hcnd)

theorem listRule44_nondegenerate_real : listRule44_nondegenerate.Holds .real :=
  rubi1212r44Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule44_nondegenerate_complex : listRule44_nondegenerate.Holds .complex :=
  rubi1212r44Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.2 #45** with `(m + p + 1) (2 c d - b e) ≠ 0` and `m < 0`: the derivative identity is `-m` times the converted condition. -/
theorem rubi1212r45Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule45_nondegenerate.conditions listRule45_nondegenerate.body listRule45_nondegenerate.result listRule45_nondegenerate.integrals := by
  intro env hc t hF
  have hW : ((env "m" + env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.int 0)) (by simp [listRule45_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hcnd : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule45_nondegenerate])
    simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hg_m := hc (.gt (.int 0) (.var "m")) (by simp [listRule45_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule45_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule45_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hgt_m : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_m
    rw [hm] at hg_m
    have h' : I.lt ((k : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule45_nondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [listRule45_nondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    exact ⟨h.1 hgt_m, h.2⟩
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, hkp, Toolkit.toInt_two]
    exact ⟨fun _ => h.1, h.2⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule45_nondegenerate, Defined, eval, recEnv, hkm, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    exact ⟨⟨fun _ => h.1, fun h' => h.2 (by omega)⟩, hW'.1, by simpa using hW'.2⟩
  · simp only [listRule45_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (k + 1) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q) t := by
      convert hΦ using 1
      simp [eval, e1, hkp, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) listRule45_nondegenerate.body = (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [listRule45_nondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    set u := ((env "m" + env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e"))⁻¹ with hu_def
    have hU : ((env "m" + env "p" + 1) * (2 * env "c" * env "d" + -1 * env "b" * env "e")) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (listRule45_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule45_nondegenerate.result) =
        fun w => -1 * env "e" * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * u + env "c" * (env "m" + 2 * env "p" + 2) * u * Φ "I1" w := by
      funext w
      simp [listRule45_nondegenerate, eval, recEnv, hkm, e2, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; ring) | ring | (funext w; simp only [id]) | (funext w; ring)
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine ((((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inl ht.1)) hlin).const_mul (-1 * env "e")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).mul_const u)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hZ1 : (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inl ht.1), sub_add_cancel]
    have hZ2 : (env "d" + env "e" * t) ^ (k + 1) = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ ht.1]; congr 1; push_cast; ring
    rw [hZ2, hZ1, Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hm, hp] at hU ⊢
    push_cast
    linear_combination (Z * Y) * ((env "d" + env "e" * t) * hU - u * (k : 𝕜) * hcnd)

theorem listRule45_nondegenerate_real : listRule45_nondegenerate.Holds .real :=
  rubi1212r45Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule45_nondegenerate_complex : listRule45_nondegenerate.Holds .complex :=
  rubi1212r45Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #35: lowering the exponent of the quadratic. -/
theorem rubi1212r35Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule35_nondegenerate.conditions
      listRule35_nondegenerate.body
      listRule35_nondegenerate.result listRule35_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule35_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, h1, -, he, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have he2 := pow_ne_zero 2 he
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + p + 1))⁻¹)).add
    (hΦ.const_mul (-(c * p * (e ^ 2 * (m + p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + p + 1)) (mul_ne_zero he h1)
  generalize (e * (m + p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e ^ 2 * (m + p + 1)) (mul_ne_zero he2 h1)
  generalize (e ^ 2 * (m + p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0
  linear_combination (-(U * W)) * hk1 - e ^ 2 * k1 * (m + 1) * U * W * hDi -
    p * k1 * U * W * e ^ 2 * hQi + p * k1 * U * W * Qi * h0

theorem listRule35_nondegenerate_fractional_real : listRule35_nondegenerate.HoldsF .real :=
  rubi1212r35Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule35_nondegenerate_fractional_complex : listRule35_nondegenerate.HoldsF .complex :=
  rubi1212r35Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #41: lowering the exponent of the linear factor by two. -/
theorem rubi1212r41Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule41_nondegenerate.conditions
      listRule41_nondegenerate.body
      listRule41_nondegenerate.result listRule41_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule41_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, -, hc, hp⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm2 := hD.mono fun v hv => K.defined_add_neg_two hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (m + p) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_two m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero hc hp)
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, inv_sq, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule41_nondegenerate_fractional_real : listRule41_nondegenerate.HoldsF .real :=
  rubi1212r41Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule41_nondegenerate_fractional_complex : listRule41_nondegenerate.HoldsF .complex :=
  rubi1212r41Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #43: lowering the exponent of the linear factor. -/
theorem rubi1212r43Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule43_nondegenerate.conditions
      listRule43_nondegenerate.body
      listRule43_nondegenerate.result listRule43_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule43_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h1, -, hc, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul ((m + p) * (2 * c * d + -(b * e)) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero hc h1)
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule43_nondegenerate_fractional_real : listRule43_nondegenerate.HoldsF .real :=
  rubi1212r43Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule43_nondegenerate_fractional_complex : listRule43_nondegenerate.HoldsF .complex :=
  rubi1212r43Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #44: the case `b = 0` of #43. -/
theorem rubi1212r44Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule44_nondegenerate.conditions
      listRule44_nondegenerate.body
      listRule44_nondegenerate.result listRule44_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule44_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, -, hc, -⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (2 * c * d * (m + p) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero hc h1)
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule44_nondegenerate_fractional_real : listRule44_nondegenerate.HoldsF .real :=
  rubi1212r44Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule44_nondegenerate_fractional_complex : listRule44_nondegenerate.HoldsF .complex :=
  rubi1212r44Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #45: raising the exponent of the linear factor. -/
theorem rubi1212r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule45_nondegenerate.conditions
      listRule45_nondegenerate.body
      listRule45_nondegenerate.result listRule45_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule45_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h1, -, -, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (-(e * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))).add
    (hΦ.const_mul (c * (m + 2 * p + 2) * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero h1 h2)
  generalize ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule45_nondegenerate_fractional_real : listRule45_nondegenerate.HoldsF .real :=
  rubi1212r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule45_nondegenerate_fractional_complex : listRule45_nondegenerate.HoldsF .complex :=
  rubi1212r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule25` with the condition `c ≠ 0`. -/
def listRule25_nondegenerate : CRule :=
  { listRule25 with
    id := listRule25.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "c") (.int 0)] }

theorem rubi1212r25Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule25_nondegenerate.conditions listRule25_nondegenerate.body
      listRule25_nondegenerate.result
      listRule25_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule25_nondegenerate, listRule25, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, h3, hc⟩ := hcs
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ1, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + b * v + c * v ^ 2) hF.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line d e t)).const_mul
      (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (p + 2) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p (K.ne_zero _ _ hF.self_of_nhds)]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hp)
  generalize (c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem listRule25_nondegenerate_fractional_real : listRule25_nondegenerate.HoldsF .real :=
  rubi1212r25Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule25_nondegenerate_fractional_complex : listRule25_nondegenerate.HoldsF .complex :=
  rubi1212r25Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `listRule26` with the condition `c ≠ 0`. -/
def listRule26_nondegenerate : CRule :=
  { listRule26 with
    id := listRule26.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "c") (.int 0)] }

theorem rubi1212r26Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" listRule26_nondegenerate.conditions listRule26_nondegenerate.body
      listRule26_nondegenerate.result
      listRule26_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule26_nondegenerate, listRule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h3, hc⟩ := hcs
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨hQ1, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_next K (f := fun v => a + c * v ^ 2) hF.self_of_nhds
    (hasDerivAt_binomial a c t)).mul (hasDerivAt_line d e t)).const_mul (e * (c * (p + 1))⁻¹)).add
    (hΦ.const_mul (-(e ^ 2 * (p + 2) * (c * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p (K.ne_zero _ _ hF.self_of_nhds)]
  have hk := mul_inv_cancel₀ (mul_ne_zero hc hp)
  generalize (c * (p + 1))⁻¹ = k at hk ⊢
  generalize P.pow (a + c * t ^ 2) p = W
  clear * - hk h0
  grind

theorem listRule26_nondegenerate_fractional_real : listRule26_nondegenerate.HoldsF .real :=
  rubi1212r26Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule26_nondegenerate_fractional_complex : listRule26_nondegenerate.HoldsF .complex :=
  rubi1212r26Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `listRule48` with the condition `e ≠ 0`. -/
def listRule48_nondegenerate : CRule :=
  { listRule48 with
    id := listRule48.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .gt (.var "a") (.int 0),
    .gt (.var "d") (.int 0),
    .or (.nint (.var "m")) (.ge (.int 0) (.var "m"))] ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
theorem rubi1212r48Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (S : SplitsPower I P) (hirr : ¬ I.lt 0 0) :
    AntiderivRecHoldsF I P "x" listRule48_nondegenerate.conditions listRule48_nondegenerate.body
      listRule48_nondegenerate.result
      listRule48_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule48_nondegenerate, listRule48, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hp, ha, hd, -, he⟩ := hcs
  have hp' : ¬ ∃ n : ℤ, p = n := fun ⟨n, hn⟩ => hp n ((I.toInt?_eq _ _).2 hn)
  have key := (hF.1.and hF.2).mono fun x hx => S a c d e m p x h0 ha hd he hp' hx.1 hx.2
  refine ⟨⟨key.mono fun x h => h.1, ?_, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  · have : d ≠ 0 := by
      rintro rfl
      exact hirr hd
    tauto
  · rwa [key.self_of_nhds.2.2] at hΦ

theorem listRule48_nondegenerate_fractional_real : listRule48_nondegenerate.HoldsF .real :=
  rubi1212r48Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real splitsPower_real
    (by norm_num [Interp.real])

theorem listRule48_nondegenerate_fractional_complex : listRule48_nondegenerate.HoldsF .complex :=
  rubi1212r48Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex splitsPower_complex
    (by norm_num [Interp.complex])

/-- `listRule29` with the condition `c ≠ 0`. -/
def listRule29_nondegenerate : CRule :=
  { listRule29 with
    id := listRule29.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .int (.app2 .add (.var "m") (.var "p")),
    .gt (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

/-- Lowering the exponent of the linear factor. -/
theorem rubi1212r29Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule29_nondegenerate.conditions listRule29_nondegenerate.body
      listRule29_nondegenerate.result listRule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule29_nondegenerate, listRule29, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hmp, -, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 2 * p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (-n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination h - (I.toInt?_eq _ _).1 hn))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul ((m + p) * (2 * c * d + -(b * e)) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero (hc) (h1))
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule29_nondegenerate_fractional_real : listRule29_nondegenerate.HoldsF .real :=
  rubi1212r29Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule29_nondegenerate_fractional_complex : listRule29_nondegenerate.HoldsF .complex :=
  rubi1212r29Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule30` with the condition `c ≠ 0`. -/
def listRule30_nondegenerate : CRule :=
  { listRule30 with
    id := listRule30.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .int (.app2 .add (.var "m") (.var "p")),
    .gt (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

/-- Lowering the exponent of the linear factor. -/
theorem rubi1212r30Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule30_nondegenerate.conditions listRule30_nondegenerate.body
      listRule30_nondegenerate.result listRule30_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule30_nondegenerate, listRule30, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hmp, -, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + 2 * p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (-n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination h - (I.toInt?_eq _ _).1 hn))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (c * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (2 * c * d * (m + p) * (c * (m + 2 * p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 1)) (mul_ne_zero (hc) (h1))
  generalize (c * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule30_nondegenerate_fractional_real : listRule30_nondegenerate.HoldsF .real :=
  rubi1212r30Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule30_nondegenerate_fractional_complex : listRule30_nondegenerate.HoldsF .complex :=
  rubi1212r30Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule31` with the condition `2 c d - b e ≠ 0`. -/
def listRule31_nondegenerate : CRule :=
  { listRule31 with
    id := listRule31.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))] ++ [.ne (.app2 .add
      (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "e")))) (.int 0)] }

/-- Raising the exponent of the linear factor. -/
theorem rubi1212r31Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule31_nondegenerate.conditions listRule31_nondegenerate.body
      listRule31_nondegenerate.result listRule31_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule31_nondegenerate, listRule31, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hmp, -, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination (I.toInt?_eq _ _).1 hn - h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (-(e * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))).add
    (hΦ.const_mul (c * (m + 2 * p + 2) * ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := (m + p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero (h1) (h2))
  generalize ((m + p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem listRule31_nondegenerate_fractional_real : listRule31_nondegenerate.HoldsF .real :=
  rubi1212r31Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule31_nondegenerate_fractional_complex : listRule31_nondegenerate.HoldsF .complex :=
  rubi1212r31Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule32` with the conditions `c ≠ 0` and `d ≠ 0`. -/
def listRule32_nondegenerate : CRule :=
  { listRule32 with
    id := listRule32.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))] ++ [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- Raising the exponent of the linear factor, `b = 0`. -/
theorem rubi1212r32Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule32_nondegenerate.conditions listRule32_nondegenerate.body
      listRule32_nondegenerate.result listRule32_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule32_nondegenerate, listRule32, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hmp, -, hc, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have h1 : m + p + 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := hmp
    exact hni (n - 1) ((I.toInt?_eq _ _).2 (by
      push_cast; linear_combination (I.toInt?_eq _ _).1 hn - h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul
      (-(e * (2 * c * d * (m + p + 1))⁻¹))).add
    (hΦ.const_mul ((m + 2 * p + 2) * (2 * d * (m + p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (m + p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero) (hc)) (hd)) (h1))
  generalize (2 * c * d * (m + p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := 2 * d * (m + p + 1))
    (mul_ne_zero (mul_ne_zero (two_ne_zero) (hd)) (h1))
  generalize (2 * d * (m + p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hk : k1 = c * k0 := by linear_combination (c * k0) * hk1 - k1 * hk0
  clear * - hk0 hk1 hDi hQi h0 hk
  grind

theorem listRule32_nondegenerate_fractional_real : listRule32_nondegenerate.HoldsF .real :=
  rubi1212r32Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule32_nondegenerate_fractional_complex : listRule32_nondegenerate.HoldsF .complex :=
  rubi1212r32Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Trading a power of the linear factor for one of the quadratic. -/
theorem rubi1212r39Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
  (hlt : ¬ I.lt (-1) (-1)) :
    AntiderivRecHoldsF I P "x" Toolkit.rubi1212r39Nondeg.conditions Toolkit.rubi1212r39Nondeg.body
      Toolkit.rubi1212r39Nondeg.result Toolkit.rubi1212r39Nondeg.integrals := by
  intro env hcs t hF
  simp [Toolkit.rubi1212r39Nondeg, Toolkit.rubi1212r39, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hd, h0, h3, -, -, -, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hlt (by rwa [eq_neg_of_add_eq_zero_left h] at h3)
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      ((2 * c * d + -(b * e)) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-((2 * c * d + -(b * e)) * (m + 2 * p + 2) *
      ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := (p + 1) * (b ^ 2 + -(4 * a * c))) (mul_ne_zero (hp) (hd))
  generalize ((p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k1 = e * k0 := by linear_combination (e * k0) * hk1 - k1 * hk0
  have hX : (2 * c * d + -(b * e)) * ((b + 2 * c * t) * (d + e * t) -
      2 * e * (a + b * t + c * t ^ 2)) = e * (b ^ 2 + -(4 * a * c)) * (d + e * t) := by
    apply mul_left_cancel₀ he
    linear_combination (-2 * (2 * c * d + -(b * e)) + 4 * c * (d + e * t)) * h0
  clear * - hk0 hk1 hDi hQi h0 he hX
  linear_combination (-(U * W)) * hk0 -
    (2 * c * d + -(b * e)) * (b + 2 * c * t) * k0 * (p + 1) * U * W * hQi -
    k0 * (p + 1) * Di * U * W * hX + ((2 * c * d + -(b * e)) * (b + 2 * c * t) -
    e * (b ^ 2 + -(4 * a * c))) * k0 * (p + 1) * U * W * hDi

/-- `S1_2_1_2.listRule39_nondegenerate`, stated through its shared definition. -/
def listRule39_nondegenerate : CRule := Toolkit.rubi1212r39Nondeg

theorem listRule39_nondegenerate_fractional_real : listRule39_nondegenerate.HoldsF .real := by
  show Toolkit.rubi1212r39Nondeg.HoldsF .real
  exact rubi1212r39Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real (by norm_num [Interp.real])

theorem listRule39_nondegenerate_fractional_complex : listRule39_nondegenerate.HoldsF .complex := by
  show Toolkit.rubi1212r39Nondeg.HoldsF .complex
  exact rubi1212r39Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex
    (by norm_num [Interp.complex])

/-- `listRule37` with the condition `e ≠ 0`. -/
def listRule37_nondegenerate : CRule :=
  { listRule37 with
    id := listRule37.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "p") (.int 0),
    .or (.ge (.var "m") (.int (-2))) (.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)),
    .or (.ge (.int 0) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "e") (.int 0)] }

omit [CharZero 𝕜] in
/-- Lowering the exponent of the quadratic by one step. -/
theorem rubi1212r37Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule37_nondegenerate.conditions listRule37_nondegenerate.body
      listRule37_nondegenerate.result listRule37_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule37_nondegenerate, listRule37, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, -, -, h1, -, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have he2 := pow_ne_zero 2 he
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_pair K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(p * (2 * c * d + -(b * e)) * (e ^ 2 * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero (he) (h1))
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := e ^ 2 * (m + 2 * p + 1)) (mul_ne_zero (pow_ne_zero 2 he) (h1))
  generalize (e ^ 2 * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : k0 = e * k1 := by linear_combination (e * k1) * hk0 - k0 * hk1
  clear * - hk0 hk1 hDi hQi h0
  linear_combination (-(U * W)) * hk1 - e ^ 2 * k1 * (m + 1) * U * W * hDi -
    2 * p * k1 * U * W * e ^ 2 * hQi + 2 * p * k1 * U * W * Qi * h0

theorem listRule37_nondegenerate_fractional_real : listRule37_nondegenerate.HoldsF .real :=
  rubi1212r37Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule37_nondegenerate_fractional_complex : listRule37_nondegenerate.HoldsF .complex :=
  rubi1212r37Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule21` with the condition `c ≠ 0`. -/
def listRule21_nondegenerate : CRule :=
  { listRule21 with
    id := listRule21.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

/-- The closed form at `m + p = 0`. -/
theorem rubi1212r21Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule21_nondegenerate.conditions listRule21_nondegenerate.body
      listRule21_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule21_nondegenerate, listRule21, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero (hc) (hp))
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0 hm
  grind

theorem listRule21_nondegenerate_fractional_real : listRule21_nondegenerate.HoldsF .real :=
  rubi1212r21Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule21_nondegenerate_fractional_complex : listRule21_nondegenerate.HoldsF .complex :=
  rubi1212r21Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule22` with the condition `c ≠ 0`. -/
def listRule22_nondegenerate : CRule :=
  { listRule22 with
    id := listRule22.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.var "m") (.var "p")) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

/-- The closed form at `m + p = 0`, `b = 0`. -/
theorem rubi1212r22Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule22_nondegenerate.conditions listRule22_nondegenerate.body
      listRule22_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule22_nondegenerate, listRule22, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hDm1 := hD.mono fun v hv => K.defined_add_neg_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m + -1) (p' := p + 1) (-1) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (c * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1)) (mul_ne_zero (hc) (hp))
  generalize (c * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, shift_neg_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0 hm
  grind

theorem listRule22_nondegenerate_fractional_real : listRule22_nondegenerate.HoldsF .real :=
  rubi1212r22Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule22_nondegenerate_fractional_complex : listRule22_nondegenerate.HoldsF .complex :=
  rubi1212r22Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule23` with the condition `2 c d - b e ≠ 0`. -/
def listRule23_nondegenerate : CRule :=
  { listRule23 with
    id := listRule23.id ++ "_nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] ++ [.ne (.app2 .add
      (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "e")))) (.int 0)] }

/-- The closed form at `m + 2 p + 2 = 0`. -/
theorem rubi1212r23Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule23_nondegenerate.conditions listRule23_nondegenerate.body
      listRule23_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule23_nondegenerate, listRule23, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hni, hm, h2⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (e * ((p + 1) * (2 * c * d + -(b * e)))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := (p + 1) * (2 * c * d + -(b * e))) (mul_ne_zero (hp) (h2))
  generalize ((p + 1) * (2 * c * d + -(b * e)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi h0
  grind

theorem listRule23_nondegenerate_fractional_real : listRule23_nondegenerate.HoldsF .real :=
  rubi1212r23Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule23_nondegenerate_fractional_complex : listRule23_nondegenerate.HoldsF .complex :=
  rubi1212r23Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- `listRule24` with the conditions `c ≠ 0` and `d ≠ 0`. -/
def listRule24_nondegenerate : CRule :=
  { listRule24 with
    id := listRule24.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] ++ [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

/-- The closed form at `m + 2 p + 2 = 0`, `b = 0`. -/
theorem rubi1212r24Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule24_nondegenerate.conditions listRule24_nondegenerate.body
      listRule24_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule24_nondegenerate, listRule24, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hni, hm, hc, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hp : p + 1 ≠ 0 := fun h => hni (-1) ((I.toInt?_eq _ _).2
    (by push_cast; linear_combination h))
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := (hasDerivAt_pair K (m' := m) (p' := p + 1) (0) (1) hD0 hQ0
    (hasDerivAt_binomial a c t) (by simp) (by simp)).const_mul (e * (2 * c * d * (p + 1))⁻¹)
  convert h using 1
  · funext v; ring
  have hk0 := mul_inv_cancel₀ (a := 2 * c * d * (p + 1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (two_ne_zero) (hc)) (hd)) (hp))
  generalize (2 * c * d * (p + 1))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_inv]
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  obtain rfl : m = -2 * p - 2 := by linear_combination hm
  clear * - hk0 hDi hQi h0
  grind

theorem listRule24_nondegenerate_fractional_real : listRule24_nondegenerate.HoldsF .real :=
  rubi1212r24Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule24_nondegenerate_fractional_complex : listRule24_nondegenerate.HoldsF .complex :=
  rubi1212r24Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

end OSR.Rubi.S1_2_1_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_1_2.listRule21_fractional_complex : OSR.Rubi.S1_2_1_2.listRule21.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule21, OSR.Rubi.S1_2_1_2.listRule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule21_fractional_real : OSR.Rubi.S1_2_1_2.listRule21.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule21, OSR.Rubi.S1_2_1_2.listRule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule21_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule22_fractional_complex : OSR.Rubi.S1_2_1_2.listRule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule22, OSR.Rubi.S1_2_1_2.listRule22_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule22_fractional_real : OSR.Rubi.S1_2_1_2.listRule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule22_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule22, OSR.Rubi.S1_2_1_2.listRule22_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule22_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule24_fractional_complex : OSR.Rubi.S1_2_1_2.listRule24.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule24, OSR.Rubi.S1_2_1_2.listRule24_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule24_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule24_fractional_real : OSR.Rubi.S1_2_1_2.listRule24.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule24_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule24, OSR.Rubi.S1_2_1_2.listRule24_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule24_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule25_fractional_complex : OSR.Rubi.S1_2_1_2.listRule25.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule25, OSR.Rubi.S1_2_1_2.listRule25_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule25_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule25_fractional_real : OSR.Rubi.S1_2_1_2.listRule25.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule25_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule25, OSR.Rubi.S1_2_1_2.listRule25_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule25_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule26_fractional_complex : OSR.Rubi.S1_2_1_2.listRule26.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule26, OSR.Rubi.S1_2_1_2.listRule26_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule26_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule26_fractional_real : OSR.Rubi.S1_2_1_2.listRule26.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule26_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule26, OSR.Rubi.S1_2_1_2.listRule26_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule26_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule29_fractional_complex : OSR.Rubi.S1_2_1_2.listRule29.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule29, OSR.Rubi.S1_2_1_2.listRule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule29_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule29_fractional_real : OSR.Rubi.S1_2_1_2.listRule29.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule29_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule29, OSR.Rubi.S1_2_1_2.listRule29_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule29_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule30_fractional_complex : OSR.Rubi.S1_2_1_2.listRule30.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule30, OSR.Rubi.S1_2_1_2.listRule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule30_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule30_fractional_real : OSR.Rubi.S1_2_1_2.listRule30.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule30_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule30, OSR.Rubi.S1_2_1_2.listRule30_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule30_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule32_fractional_complex : OSR.Rubi.S1_2_1_2.listRule32.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule32, OSR.Rubi.S1_2_1_2.listRule32_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule32_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule32_fractional_real : OSR.Rubi.S1_2_1_2.listRule32.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule32_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule32, OSR.Rubi.S1_2_1_2.listRule32_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule32_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule35_complex : OSR.Rubi.S1_2_1_2.listRule35.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.listRule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule35, OSR.Rubi.S1_2_1_2.listRule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h2 := h (.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule35_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_2.listRule35_fractional_complex : OSR.Rubi.S1_2_1_2.listRule35.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule35, OSR.Rubi.S1_2_1_2.listRule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h2 := h (.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule35_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule35_fractional_real : OSR.Rubi.S1_2_1_2.listRule35.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule35, OSR.Rubi.S1_2_1_2.listRule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h2 := h (.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule35_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule35_real : OSR.Rubi.S1_2_1_2.listRule35.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule35_nondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule35, OSR.Rubi.S1_2_1_2.listRule35_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h2 := h (.or (.gt (.int (-2)) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h5 := h (.ne (.var "e") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      have h6 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule35])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule35_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.listRule37_fractional_complex : OSR.Rubi.S1_2_1_2.listRule37.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule37, OSR.Rubi.S1_2_1_2.listRule37_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule37_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule37_fractional_real : OSR.Rubi.S1_2_1_2.listRule37.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule37_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule37, OSR.Rubi.S1_2_1_2.listRule37_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule37_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule39_fractional_complex : OSR.Rubi.S1_2_1_2.listRule39.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule39_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule39, OSR.Rubi.S1_2_1_2.listRule39_nondegenerate, OSR.Toolkit.rubi1212r39Nondeg, OSR.Toolkit.rubi1212r39]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule39_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule39_fractional_real : OSR.Rubi.S1_2_1_2.listRule39.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule39_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule39, OSR.Rubi.S1_2_1_2.listRule39_nondegenerate, OSR.Toolkit.rubi1212r39Nondeg, OSR.Toolkit.rubi1212r39]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule39_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule41_complex : OSR.Rubi.S1_2_1_2.listRule41.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.listRule41_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule41, OSR.Rubi.S1_2_1_2.listRule41_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule41_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_2.listRule41_fractional_complex : OSR.Rubi.S1_2_1_2.listRule41.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule41_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule41, OSR.Rubi.S1_2_1_2.listRule41_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule41_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule41_fractional_real : OSR.Rubi.S1_2_1_2.listRule41.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule41_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule41, OSR.Rubi.S1_2_1_2.listRule41_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule41_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule41_real : OSR.Rubi.S1_2_1_2.listRule41.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule41_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule41, OSR.Rubi.S1_2_1_2.listRule41_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule41])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule41_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.listRule43_complex : OSR.Rubi.S1_2_1_2.listRule43.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.listRule43_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule43, OSR.Rubi.S1_2_1_2.listRule43_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule43_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_2.listRule43_fractional_complex : OSR.Rubi.S1_2_1_2.listRule43.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule43_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule43, OSR.Rubi.S1_2_1_2.listRule43_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule43_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule43_fractional_real : OSR.Rubi.S1_2_1_2.listRule43.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule43_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule43, OSR.Rubi.S1_2_1_2.listRule43_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule43_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule43_real : OSR.Rubi.S1_2_1_2.listRule43.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule43_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule43, OSR.Rubi.S1_2_1_2.listRule43_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h3 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h4 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule43])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule43_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.listRule44_complex : OSR.Rubi.S1_2_1_2.listRule44.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_1_2.listRule44_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule44, OSR.Rubi.S1_2_1_2.listRule44_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule44_nondegenerate_complex

theorem OSR.Rubi.S1_2_1_2.listRule44_fractional_complex : OSR.Rubi.S1_2_1_2.listRule44.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule44_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule44, OSR.Rubi.S1_2_1_2.listRule44_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_1_2.listRule44_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule44_fractional_real : OSR.Rubi.S1_2_1_2.listRule44.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule44_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule44, OSR.Rubi.S1_2_1_2.listRule44_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule44_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_1_2.listRule44_real : OSR.Rubi.S1_2_1_2.listRule44.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_1_2.listRule44_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_1_2.listRule44, OSR.Rubi.S1_2_1_2.listRule44_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_1_2.listRule44])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_1_2.listRule44_nondegenerate_real

theorem OSR.Rubi.S1_2_1_2.listRule48_fractional_complex : OSR.Rubi.S1_2_1_2.listRule48.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_1_2.listRule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule48, OSR.Rubi.S1_2_1_2.listRule48_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule48_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_1_2.listRule48_fractional_real : OSR.Rubi.S1_2_1_2.listRule48.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_1_2.listRule48_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_2_1_2.listRule48, OSR.Rubi.S1_2_1_2.listRule48_nondegenerate]) (by simp)
    OSR.Rubi.S1_2_1_2.listRule48_nondegenerate_fractional_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule27_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule27.conditions listRule27.body listRule27.result listRule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, hq1, -, ⟨k1, rfl⟩, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H5 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b
      * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp2 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = ((b * e - c * d + c * e
        * x)) / (e ^ 2) by (field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ H5)
  have hp3 := L.int_pow (v := d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x
      * e⁻¹) (e := (k1 : 𝕜)) (r := (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * d⁻¹ + c * x * e⁻¹ = (b * e - c * d + c * e * x)
          * e ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul e,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  simp only [hp1.2, hp2.2, hp3.2]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn4 : (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (b * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ = ((b * e - c * d + c * e
        * x) ^ k1) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X4 at *; generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero ((zpow_ne_zero k1 hn2)) (pow_ne_zero _ (zpow_ne_zero k1 H5))
  refine ⟨⟨hp2.1, ⟨⟨H4, H5⟩, hp3.1⟩, hn4⟩, ?_⟩
  have hx2 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  field_simp

theorem listRule27_fractional_real : listRule27.HoldsF .real := listRule27_linear Laws.real

theorem listRule27_fractional_complex : listRule27.HoldsF .complex := listRule27_linear Laws.complex

theorem listRule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule28.conditions listRule28.body listRule28.result listRule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [listRule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, -, ⟨k1, rfl⟩, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz1)
  have hz2 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.int_pow (v := -(c * d ^ 2) / e ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * c ^ k1
      * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹) k1 (H6)
      (by ring) (by
      rw [show -(c * d ^ 2) / e ^ 2 = (-1 : 𝕜) * c * d ^ (2 : ℤ) * e ^ (-2 : ℤ) by (field_simp),
          mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d, ← zpow_mul e,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1, hz2])
  have hn2 : -d + e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-d + e * x) * (c * (d + e
        * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hb1 : (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) ^ k1 = c ^ k1 * (-d + e * x) ^ k1 * (d + e
      * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = c * (-d + e * x) * (d + e * x)
        * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2]
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p * (c ^ k1
      * (-d + e * x) ^ k1 * (d + e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d + -1 * e * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hp5 := L.int_pow (v := d + -1 * e * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-d + e
      * x) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show d + -1 * e * x = (-1 : 𝕜) * (-d + e * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hn4 : (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ ≠ 0 := by
    rw [show (-1 : 𝕜) ^ k1 * c ^ k1 * (d ^ k1) ^ 2 * ((e ^ k1) ^ 2)⁻¹ = ((-1 : 𝕜) ^ k1 * c ^ k1
        * (d ^ k1) ^ 2) / ((e ^ k1) ^ 2) by (generalize e ^ k1 = X6 at *; generalize c ^ k1 = X5 at *; generalize (-1 : 𝕜) ^ k1 = X4 at *; generalize d ^ k1 = X3 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (zpow_ne_zero k1 H3))) (pow_ne_zero _ (zpow_ne_zero k1 H4))
  refine ⟨⟨hp4.1, hp5.1, mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩,
      ⟨hp2.1, hp3.1, hn4⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k1 with hsg | hsg
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
    generalize (d + e * x) ^ k1 = X2 at *
    generalize d ^ k1 = X3 at *
    generalize c ^ k1 = X5 at *
    generalize e ^ k1 = X6 at *
    generalize (-d + e * x) ^ k1 = X7 at *
    field_simp
  · rw [hsg]
    have hx2 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
    have hx3 : (-d + e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
    have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
    have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
    generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p = X1 at *
    generalize (d + e * x) ^ k1 = X2 at *
    generalize d ^ k1 = X3 at *
    generalize c ^ k1 = X5 at *
    generalize e ^ k1 = X6 at *
    generalize (-d + e * x) ^ k1 = X7 at *
    field_simp

theorem listRule28_fractional_real : listRule28.HoldsF .real := listRule28_linear Laws.real

theorem listRule28_fractional_complex : listRule28.HoldsF .complex := listRule28_linear Laws.complex

end

end OSR.Rubi.S1_2_1_2
