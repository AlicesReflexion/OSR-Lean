module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_7

section
open Calculus

/-- RUBI 4.3.7, Toolkit.Statements.Helpers.integrationRecovered_source rule 3 (OSR legacy ID). -/
def rule4_source : CRule where
  id := "integration.source_4_3_7_r3"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:3"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_pow (.app1 .tan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_z
    2)))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "x") (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b"))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v
    "b")) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z (-1)) (Toolkit.Statements.Helpers.integrationRecovered_v "b"))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))) (Toolkit.Statements.Helpers.integrationRecovered_v "osrIntegral1")))
  integrals := [("osrIntegral1", (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_pow (.app1 .sec (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_add
    (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (Toolkit.Statements.Helpers.integrationRecovered_pow (.app1 .tan (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x")))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [(.ne (Toolkit.Statements.Helpers.integrationRecovered_v "a") (Toolkit.Statements.Helpers.integrationRecovered_v "b"))]
  priority := 104135
  description := "RUBI 4.3.7, source rule 3 (OSR legacy ID)"
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:3"
    "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#3" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.7 #4 -/
def rule6 : CRule where
  id := "integration.rubi_4_3_7_r4"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))]
  independent := ["a", "b", "c", "e", "f", "n", "p"]
  priority := 204878
  description := "RUBI 4.3.7 #4"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:4" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#4"

/-- RUBI 4.3.7 #6 -/
def rule12 : CRule where
  id := "integration.rubi_4_3_7_r6"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  priority := 204884
  description := "RUBI 4.3.7 #6"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:6" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#6"

/-- RUBI 4.3.7 #9 -/
def rule16 : CRule where
  id := "integration.rubi_4_3_7_r9"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  priority := 204888
  description := "RUBI 4.3.7 #9"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:9" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#9"

/-- RUBI 4.3.7 #10 -/
def rule17 : CRule where
  id := "integration.rubi_4_3_7_r10"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.pow (.var "d") (.app2 .mul (.var "n") (.var "p"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "n", "p"]
  conditions := [.nint (.var "m"),
    .int (.var "n"),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204889
  description := "RUBI 4.3.7 #10"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:10" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#10"

/-- RUBI 4.3.7 #13 -/
def rule24 : CRule where
  id := "integration.rubi_4_3_7_r13"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  independent := ["d", "e", "f", "m", "a", "b", "c", "n", "p"]
  priority := 204896
  description := "RUBI 4.3.7 #13"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:13" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#13"

end

end OSR.Rubi.S4_3_7
