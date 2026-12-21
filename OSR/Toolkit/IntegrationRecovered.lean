module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_1_2.Stated
public import OSR.Rubi.C1.S1_1_1_4.Stated
public import OSR.Rubi.C1.S1_1_2_1.Proofs1
public import OSR.Rubi.C1.S1_1_2_3.Stated
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_9.Proofs2
public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.C1.S1_2_1_3.Proofs1
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_2_7.Stated
public import OSR.Rubi.C1.S1_4_1.Proofs1
public import OSR.Rubi.C1.S1_4_3.Proofs1
public import OSR.Rubi.C1.S1_4_3.Proofs2
public import OSR.Rubi.C3.S3_3.Stated
public import OSR.Rubi.C4.S4_1_0_1.Stated
public import OSR.Rubi.C4.S4_1_0_2.Stated
public import OSR.Rubi.C4.S4_1_1_1.Stated
public import OSR.Rubi.C4.S4_1_1_3.Stated
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Rubi.C4.S4_1_2_2.Stated
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Rubi.C4.S4_1_6.Stated
public import OSR.Rubi.C4.S4_1_7.Stated
public import OSR.Rubi.C4.S4_3_10.Stated
public import OSR.Rubi.C4.S4_3_12.Stated
public import OSR.Rubi.C4.S4_3_1_2.Stated
public import OSR.Rubi.C4.S4_3_2_1.Stated
public import OSR.Rubi.C4.S4_3_7.Stated
public import OSR.Rubi.C4.S4_5_1_1.Stated
public import OSR.Rubi.C4.S4_5_1_2.Stated
public import OSR.Rubi.C4.S4_5_1_4.Stated
public import OSR.Rubi.C4.S4_5_2_1.Stated
public import OSR.Rubi.C4.S4_5_2_2.Stated
public import OSR.Rubi.C4.S4_5_3_1.Stated
public import OSR.Rubi.C4.S4_5_4_1.Stated
public import OSR.Rubi.C4.S4_7_4.Stated
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Rubi.C6.S6_7_9.Stated
public import OSR.Rubi.C7.S7_2_3.Stated
public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.IntegrationRecovered

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open Calculus

/-- RUBI 4.1.2.3, Statements.Helpers.integrationRecovered_source rule 21 (OSR legacy ID). -/
def rubi_4_1_2_3_r21 : CRule where
  id := "integration.source_4_1_2_3_r21"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:21"
  x := "x"
  shape := .antiderivRec
  body := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))
    (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))) (Statements.Helpers.integrationRecovered_pow (.app1
    .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_z (-1))))
  result := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x"))))))
    (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))) (Statements.Helpers.integrationRecovered_pow
    (.app1 .cos (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_z (-1)))) (Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (.app1 .cot (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_v "c")) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_v "a")) (Statements.Helpers.integrationRecovered_v "d"))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow
    (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1))
    (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "d") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0))]
  priority := 103490
  description := "RUBI 4.1.2.3, source rule 21 (OSR legacy ID)"
  provenance := Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:21"
    "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#21" "4.16.1"

/-- RUBI 4.5.2.1, Statements.Helpers.integrationRecovered_source rule 29 (OSR legacy ID). -/
def rubi_4_5_2_1_r29 : CRule where
  id := "integration.source_4_5_2_1_r29"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:29"
  x := "x"
  shape := .antiderivRec
  body := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_root
    (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2)))
  result := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x"))))))
    (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_root (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_z 2))) (Statements.Helpers.integrationRecovered_pow
    (.app1 .cot (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_z (-1)))) (Statements.Helpers.integrationRecovered_v "osrIntegral1"))
  integrals := [("osrIntegral1", (.app1 .cot (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.ne (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_v "c")) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_v "a")) (Statements.Helpers.integrationRecovered_v "d"))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow
    (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0)), (.eq (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_z 2)) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1))
    (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_v "d") (Statements.Helpers.integrationRecovered_z 2)))) (Statements.Helpers.integrationRecovered_z 0))]
  priority := 104400
  description := "RUBI 4.5.2.1, source rule 29 (OSR legacy ID)"
  provenance := Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:29"
    "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#29" "4.16.1"

/-- RUBI 4.5.2.1, Statements.Helpers.integrationRecovered_source rule 39 (OSR legacy ID). -/
def rubi_4_5_2_1_r39 : CRule where
  id := "integration.source_4_5_2_1_r39"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:39"
  x := "x"
  shape := .antiderivRec
  body := (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "a") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_v "m")) (Statements.Helpers.integrationRecovered_pow
    (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "c") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "d") (.app1 .csc (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_v "n")))
  result := (Statements.Helpers.integrationRecovered_v "osrIntegral1")
  integrals := [("osrIntegral1", (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "a") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v
    "f") (Statements.Helpers.integrationRecovered_v "x")))))) (Statements.Helpers.integrationRecovered_v "m")) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "d") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "c") (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v
    "x")))))) (Statements.Helpers.integrationRecovered_v "n"))) (Statements.Helpers.integrationRecovered_pow (Statements.Helpers.integrationRecovered_pow (.app1 .sin (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "e") (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "f") (Statements.Helpers.integrationRecovered_v "x")))) (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "m") (Statements.Helpers.integrationRecovered_v "n"))) (Statements.Helpers.integrationRecovered_z
    (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [(.ne (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_v "b") (Statements.Helpers.integrationRecovered_v "c")) (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_mul (Statements.Helpers.integrationRecovered_z (-1)) (Statements.Helpers.integrationRecovered_v "a")) (Statements.Helpers.integrationRecovered_v "d"))) (Statements.Helpers.integrationRecovered_z 0)), (Cond.int (Statements.Helpers.integrationRecovered_v
    "m")), (Cond.int (Statements.Helpers.integrationRecovered_v "n")), (.ge (Statements.Helpers.integrationRecovered_add (Statements.Helpers.integrationRecovered_v "m") (Statements.Helpers.integrationRecovered_v "n")) (Statements.Helpers.integrationRecovered_z (-2)))]
  priority := 104410
  description := "RUBI 4.5.2.1, source rule 39 (OSR legacy ID)"
  provenance := Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:39"
    "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#39" "4.16.1"

def Helpers.integrationRecovered_part1 : List CEntry := [
  { rule := Rubi.S1_1_1_2.listRule22_source, ruleDecl := ``Rubi.S1_1_1_2.listRule22_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_1_1_2.listRule23_source, ruleDecl := ``Rubi.S1_1_1_2.listRule23_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_1_1_4.listRule28_source, ruleDecl := ``Rubi.S1_1_1_4.listRule28_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_1_2_1.rule18_source, ruleDecl := ``Rubi.S1_1_2_1.rule18_source,
    proofs := [], unproved := [],
    counterexamples := [(.real, ``Rubi.S1_1_2_1.rule18_source_counterexample_real)], findings := ["Same pattern, guards and result as integration.rubi_1_1_3_1_r21.", "counterexample: at b = 3 and the other metavariables 0 the conditions hold and the integrand is defined near x = 3, but the integrand of the first integral in the result is not defined where it is evaluated for x = 3 (Lean theorem rubi1131r21_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.", "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.", "conditions: RUBI's Not[GtQ[a, 0]] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcard b. of the v0.1 pattern is an ordinary metavariable; the v1 rule does not match the instances with RUBI's default value.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_1_2_3.rule12_source, ruleDecl := ``Rubi.S1_1_2_3.rule12_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_1_2_7.rule38_source, ruleDecl := ``Rubi.S1_1_2_7.rule38_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_1_2_9.rule36_source, ruleDecl := ``Rubi.S1_1_2_9.rule36_source,
    proofs := [], unproved := [],
    counterexamples := [(.real, ``Rubi.S1_1_2_9.rule36_source_counterexample_real), (.complex, ``Rubi.S1_1_2_9.rule36_source_counterexample_complex)], findings := ["Same pattern, guards and result as integration.rubi_1_2_1_3_r14.", "counterexample: at e = 1, f = 1, g = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1213r14_counterexample_real and rubi1213r14_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.", "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.", "conditions: RUBI's EqQ[Add[Multiply[a, e, g], Multiply[-1, c, d, f, Add[Multiply[2, p], 3]]], 0]; NeQ[p, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcards d., e., f., g. and c. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_1_1.listRule12_source, ruleDecl := ``Rubi.S1_2_1_1.listRule12_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_1_2.listRule97_source, ruleDecl := ``Rubi.S1_2_1_2.listRule97_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_1_3.rule5_source, ruleDecl := ``Rubi.S1_2_1_3.rule5_source,
    proofs := [], unproved := [],
    counterexamples := [(.real, ``Rubi.S1_2_1_3.rule5_source_counterexample_real), (.complex, ``Rubi.S1_2_1_3.rule5_source_counterexample_complex)], findings := ["Same pattern, guards and result as integration.rubi_1_2_1_3_r5.", "counterexample: at a = 1, e = 1, f = 1, g = 1, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1213r5_counterexample_real and rubi1213r5_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.", "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.", "conditions: RUBI's EqQ[Add[Power[b, 2], Multiply[-1, 4, a, c]], 0]; EqQ[Add[m, Multiply[2, p], 3], 0]; EqQ[Add[Multiply[2, c, f], Multiply[-1, b, g]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcards d., e., m., g., b., c. and p. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationRecovered_part2 : List CEntry := [
  { rule := Rubi.S1_2_2_3.rule77_source, ruleDecl := ``Rubi.S1_2_2_3.rule77_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_2_3.rule78_source, ruleDecl := ``Rubi.S1_2_2_3.rule78_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_4_1.rule26_source, ruleDecl := ``Rubi.S1_4_1.rule26_source,
    proofs := [], unproved := [],
    counterexamples := [(.real, ``Rubi.S1_4_1.rule26_source_counterexample_real), (.complex, ``Rubi.S1_4_1.rule26_source_counterexample_complex)], findings := ["Same pattern, guards and result as integration.rubi_1_1_1_7_r6.", "counterexample: at b2 = 1, m = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1117r6_counterexample_real and rubi1117r6_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.", "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.", "conditions: RUBI's EqQ[Add[Multiply[a2, b1], Multiply[a1, b2]], 0]; EqQ[Add[m, Multiply[-1, 2, n], 1], 0]; NeQ[p, -1] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcards m., b1., n. and b2. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_2_7.listRule10_source, ruleDecl := ``Rubi.S1_2_2_7.listRule10_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_2_7.listRule11_source, ruleDecl := ``Rubi.S1_2_2_7.listRule11_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_2_2_7.listRule12_source, ruleDecl := ``Rubi.S1_2_2_7.listRule12_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_4_3.rule12_source, ruleDecl := ``Rubi.S1_4_3.rule12_source,
    proofs := [], unproved := [.complex],
    counterexamples := [(.real, ``Rubi.S1_4_3.rule12_source_counterexample_real)], findings := ["Same pattern, guards and result as integration.rubi_1_3_3_r7.", "counterexample: at a = 1, d = 1, f = 1, g = 1, h = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi133r7_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.", "conditions: RUBI's EqQ[Add[Power[Add[Multiply[e, g], Multiply[-1, d, h]], 2], Multiply[-1, Power[f, 2], Add[Multiply[c, Power[g, 2]], Multiply[-1, b, g, h], Multiply[a, Power[h, 2]]]]], 0]; EqQ[Add[Multiply[2, Power[e, 2], g], Multiply[-1, 2, d, e, h], Multiply[-1, Power[f, 2], Add[Multiply[2, c, g], Multiply[-1, b, h]]]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcards g., h., d., e., f., a., b. and c. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_4_3.rule29_source, ruleDecl := ``Rubi.S1_4_3.rule29_source,
    proofs := [], unproved := [.complex],
    counterexamples := [(.real, ``Rubi.S1_4_3.rule29_source_counterexample_real)], findings := ["Same pattern, guards and result as integration.rubi_1_3_3_r22.", "counterexample: at c = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorem rubi133r22_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add.", "conditions: RUBI's EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], c]], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcards b. and d. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S1_4_3.rule31_source, ruleDecl := ``Rubi.S1_4_3.rule31_source,
    proofs := [(.real, ``Rubi.S1_4_3.rule31_source_real)], unproved := [.complex],
    counterexamples := [], findings := ["Same pattern, guards and result as integration.rubi_1_3_3_r24.", "residual integrals: the result contains Int[…], exported as int(λx. H)(x) (the calculus1#int FMP form); the statement holds for every choice of antiderivatives of the residual integrands. The reference rewriter does not apply this rule.", "conditions: RUBI's EqQ[Add[Power[a, 2], Multiply[-1, Power[b, 2], d]], 0]; EqQ[Add[Multiply[Power[b, 2], c, e], a], 0] become OSR v1 conditions (relation1#neq, relation1#eq, relation1#gt, set1#in with setname1#Z), read semantically on defined values.", "matching: the optional wildcards e., a., b. and d. of the v0.1 pattern are ordinary metavariables; the v1 rule does not match the instances with RUBI's default values.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S3_3.rule5_source, ruleDecl := ``Rubi.S3_3.rule5_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationRecovered_part3 : List CEntry := [
  { rule := Rubi.S4_1_0_1.rule12_source, ruleDecl := ``Rubi.S4_1_0_1.rule12_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_0_2.rule26_source, ruleDecl := ``Rubi.S4_1_0_2.rule26_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_1_1.rule33_source, ruleDecl := ``Rubi.S4_1_1_1.rule33_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_1_3.rule26_source, ruleDecl := ``Rubi.S4_1_1_3.rule26_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_1.rule8_source, ruleDecl := ``Rubi.S4_1_2_1.rule8_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_1.rule41_source, ruleDecl := ``Rubi.S4_1_2_1.rule41_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_1.rule47_source, ruleDecl := ``Rubi.S4_1_2_1.rule47_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_1.rule48_source, ruleDecl := ``Rubi.S4_1_2_1.rule48_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_1.rule75_source, ruleDecl := ``Rubi.S4_1_2_1.rule75_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_2.rule75_source, ruleDecl := ``Rubi.S4_1_2_2.rule75_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationRecovered_part4 : List CEntry := [
  { rule := Rubi.S4_1_2_2.rule76_source, ruleDecl := ``Rubi.S4_1_2_2.rule76_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_2.rule78_source, ruleDecl := ``Rubi.S4_1_2_2.rule78_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule3_source, ruleDecl := ``Rubi.S4_1_2_3.rule3_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule6_source, ruleDecl := ``Rubi.S4_1_2_3.rule6_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule7_source, ruleDecl := ``Rubi.S4_1_2_3.rule7_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule11_source, ruleDecl := ``Rubi.S4_1_2_3.rule11_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule12_source, ruleDecl := ``Rubi.S4_1_2_3.rule12_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule13_source, ruleDecl := ``Rubi.S4_1_2_3.rule13_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule15_source, ruleDecl := ``Rubi.S4_1_2_3.rule15_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule16_source, ruleDecl := ``Rubi.S4_1_2_3.rule16_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationRecovered_part5 : List CEntry := [
  { rule := Rubi.S4_1_2_3.rule17_source, ruleDecl := ``Rubi.S4_1_2_3.rule17_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule19_source, ruleDecl := ``Rubi.S4_1_2_3.rule19_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule20_source, ruleDecl := ``Rubi.S4_1_2_3.rule20_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := rubi_4_1_2_3_r21, ruleDecl := ``rubi_4_1_2_3_r21,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_2_3.rule22_source, ruleDecl := ``Rubi.S4_1_2_3.rule22_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_3_1.rule4_source, ruleDecl := ``Rubi.S4_1_3_1.rule4_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_3_1.rule17_source, ruleDecl := ``Rubi.S4_1_3_1.rule17_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_3_1.rule20_source, ruleDecl := ``Rubi.S4_1_3_1.rule20_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_3_1.rule40_source, ruleDecl := ``Rubi.S4_1_3_1.rule40_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_3_1.rule41_source, ruleDecl := ``Rubi.S4_1_3_1.rule41_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationRecovered_part6 : List CEntry := [
  { rule := Rubi.S4_1_4_2.rule32_source, ruleDecl := ``Rubi.S4_1_4_2.rule32_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_6.rule50_source, ruleDecl := ``Rubi.S4_1_6.rule50_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#sec (sec z = 1/cos z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_6.rule51_source, ruleDecl := ``Rubi.S4_1_6.rule51_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#csc (csc z = 1/sin z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_1_7.rule15_source, ruleDecl := ``Rubi.S4_1_7.rule15_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_1_2.rule4_source, ruleDecl := ``Rubi.S4_3_1_2.rule4_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_2_1.rule11_source, ruleDecl := ``Rubi.S4_3_2_1.rule11_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_2_1.rule13_source, ruleDecl := ``Rubi.S4_3_2_1.rule13_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_2_1.rule15_source, ruleDecl := ``Rubi.S4_3_2_1.rule15_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_2_1.rule25_source, ruleDecl := ``Rubi.S4_3_2_1.rule25_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_2_1.rule44_source, ruleDecl := ``Rubi.S4_3_2_1.rule44_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.integrationRecovered_part7 : List CEntry := [
  { rule := Rubi.S4_3_7.rule4_source, ruleDecl := ``Rubi.S4_3_7.rule4_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#sec (sec z = 1/cos z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_10.rule9_source, ruleDecl := ``Rubi.S4_3_10.rule9_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_10.rule12_source, ruleDecl := ``Rubi.S4_3_10.rule12_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_3_12.rule6_source, ruleDecl := ``Rubi.S4_3_12.rule6_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_1.rule11_source, ruleDecl := ``Rubi.S4_5_1_1.rule11_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule8_source, ruleDecl := ``Rubi.S4_5_1_2.rule8_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#csc (csc z = 1/sin z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule9_source, ruleDecl := ``Rubi.S4_5_1_2.rule9_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule15_source, ruleDecl := ``Rubi.S4_5_1_2.rule15_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule16_source, ruleDecl := ``Rubi.S4_5_1_2.rule16_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule18_source, ruleDecl := ``Rubi.S4_5_1_2.rule18_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.part8 : List CEntry := [
  { rule := Rubi.S4_5_1_2.rule21_source, ruleDecl := ``Rubi.S4_5_1_2.rule21_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#gt is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule22_source, ruleDecl := ``Rubi.S4_5_1_2.rule22_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule43_source, ruleDecl := ``Rubi.S4_5_1_2.rule43_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule71_source, ruleDecl := ``Rubi.S4_5_1_2.rule71_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule73_source, ruleDecl := ``Rubi.S4_5_1_2.rule73_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_2.rule77_source, ruleDecl := ``Rubi.S4_5_1_2.rule77_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_4.rule5_source, ruleDecl := ``Rubi.S4_5_1_4.rule5_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#csc (csc z = 1/sin z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_1_4.rule14_source, ruleDecl := ``Rubi.S4_5_1_4.rule14_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule14_source, ruleDecl := ``Rubi.S4_5_2_1.rule14_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule18_source, ruleDecl := ``Rubi.S4_5_2_1.rule18_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.part9 : List CEntry := [
  { rule := Rubi.S4_5_2_1.rule23_source, ruleDecl := ``Rubi.S4_5_2_1.rule23_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule28_source, ruleDecl := ``Rubi.S4_5_2_1.rule28_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := rubi_4_5_2_1_r29, ruleDecl := ``rubi_4_5_2_1_r29,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule31_source, ruleDecl := ``Rubi.S4_5_2_1.rule31_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule32_source, ruleDecl := ``Rubi.S4_5_2_1.rule32_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule33_source, ruleDecl := ``Rubi.S4_5_2_1.rule33_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule34_source, ruleDecl := ``Rubi.S4_5_2_1.rule34_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule36_source, ruleDecl := ``Rubi.S4_5_2_1.rule36_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_1.rule37_source, ruleDecl := ``Rubi.S4_5_2_1.rule37_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := rubi_4_5_2_1_r39, ruleDecl := ``rubi_4_5_2_1_r39,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; relation1#geq is interpreted over ℂ between real values only (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.part10 : List CEntry := [
  { rule := Rubi.S4_5_2_2.rule3_source, ruleDecl := ``Rubi.S4_5_2_2.rule3_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule16_source, ruleDecl := ``Rubi.S4_5_2_2.rule16_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule18_source, ruleDecl := ``Rubi.S4_5_2_2.rule18_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule23_source, ruleDecl := ``Rubi.S4_5_2_2.rule23_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule27_source, ruleDecl := ``Rubi.S4_5_2_2.rule27_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule28_source, ruleDecl := ``Rubi.S4_5_2_2.rule28_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule31_source, ruleDecl := ``Rubi.S4_5_2_2.rule31_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule32_source, ruleDecl := ``Rubi.S4_5_2_2.rule32_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule34_source, ruleDecl := ``Rubi.S4_5_2_2.rule34_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_2_2.rule36_source, ruleDecl := ``Rubi.S4_5_2_2.rule36_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.part11 : List CEntry := [
  { rule := Rubi.S4_5_3_1.rule40_source, ruleDecl := ``Rubi.S4_5_3_1.rule40_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_3_1.rule42_source, ruleDecl := ``Rubi.S4_5_3_1.rule42_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; arith1#root is interpreted over ℂ as the principal square root exp(log z / 2), defined off the negative reals (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_5_4_1.rule11_source, ruleDecl := ``Rubi.S4_5_4_1.rule11_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#csc (csc z = 1/sin z) is interpreted over ℂ as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_4.rule1_source, ruleDecl := ``Rubi.S4_7_4.rule1_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_4.rule2_source, ruleDecl := ``Rubi.S4_7_4.rule2_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_4.rule3_source, ruleDecl := ``Rubi.S4_7_4.rule3_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_4.rule24_source, ruleDecl := ``Rubi.S4_7_4.rule24_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arcsin is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S4_7_4.rule25_source, ruleDecl := ``Rubi.S4_7_4.rule25_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arcsin is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_3_7.rule53_source, ruleDecl := ``Rubi.S5_3_7.rule53_source,
    proofs := [], unproved := [.real, .complex],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S5_3_7.rule55_source, ruleDecl := ``Rubi.S5_3_7.rule55_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

def Helpers.part12 : List CEntry := [
  { rule := Rubi.S6_7_9.rule46_source, ruleDecl := ``Rubi.S6_7_9.rule46_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S6_7_9.rule47_source, ruleDecl := ``Rubi.S6_7_9.rule47_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_2_3.rule4_source, ruleDecl := ``Rubi.S7_2_3.rule4_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: unsupported. The pinned registry has no complex interpretation for transc1#arccosh.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule27_source, ruleDecl := ``Rubi.S7_3_7.rule27_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule29_source, ruleDecl := ``Rubi.S7_3_7.rule29_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule31_source, ruleDecl := ``Rubi.S7_3_7.rule31_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule33_source, ruleDecl := ``Rubi.S7_3_7.rule33_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); transc1#coth is interpreted over ℂ as cosh z / sinh z, as in the CMP; no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] },
  { rule := Rubi.S7_3_7.rule45_source, ruleDecl := ``Rubi.S7_3_7.rule45_source,
    proofs := [], unproved := [.real],
    counterexamples := [], findings := ["The source conditions are transcribed. A derivative proof or a counterexample is pending.", "complex: not proved; transc1#arctanh is interpreted over ℂ as the principal value off its branch cuts (provisional mapping); no complex proof is given yet.", "Optional source patterns are explicit metavariables in v1; omitted arguments are not matched."] }
]

end

end OSR.Toolkit
