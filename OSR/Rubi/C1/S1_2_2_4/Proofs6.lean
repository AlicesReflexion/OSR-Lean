module

public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_2.Lemmas
public import OSR.Rubi.C1.S1_2_2_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.IntegrationRec113
public import OSR.Toolkit.IntegrationRec3
public import OSR.Toolkit.IntegrationRec5
public import OSR.Toolkit.IntegrationRec54
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_2_2_4

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_2_4

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_2_2_4_r58 with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked) -/
def listRule58_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r58_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)]
  priority := 9049
  description := "rubi_1_2_2_4_r58 with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:58" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#58"

/-- rubi_1_2_2_4_r56 with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked) -/
def listRule56_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r56_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 4))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m"),
    .ne (.pow (.var "d") (.int 2)) (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)]
  priority := 9083
  description := "rubi_1_2_2_4_r56 with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#56"

/-- rubi_1_2_2_4_r57 with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked) -/
def listRule57_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r57_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.var "e")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)]
  priority := 9096
  description := "rubi_1_2_2_4_r57 with NeQ[Multiply[d, e], 0]; NeQ[Multiply[d, e, Power[f, 2]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:57" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#57"

/-- rubi_1_2_2_4_r55 with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked) -/
def listRule55_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r55_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 4))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m"),
    .ne (.pow (.var "d") (.int 2)) (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)]
  priority := 9114
  description := "rubi_1_2_2_4_r55 with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:55" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#55"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec113_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec113_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_2_2_4_r59 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3] -/
def listRule59_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r59_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 3)]
  priority := 9311
  description := "rubi_1_2_2_4_r59 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#59"

/-- rubi_1_2_2_4_r60 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3] -/
def listRule60_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r60_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 4)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 3)]
  priority := 9312
  description := "rubi_1_2_2_4_r60 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 3]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#60"

/-- rubi_1_2_2_4_r61 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1] -/
def listRule61_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r61_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.int 2))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1)]
  priority := 9313
  description := "rubi_1_2_2_4_r61 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[-1, b, d, e], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#61"

/-- rubi_1_2_2_4_r62 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1] -/
def listRule62_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_4_r62_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.int 2))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1)]
  priority := 9314
  description := "rubi_1_2_2_4_r62 with NeQ[Add[Multiply[c, Power[d, 2]], Multiply[a, Power[e, 2]]], 0]; GtQ[m, 1]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#62"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1224r59Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule59_nondegenerate.conditions listRule59_nondegenerate.body listRule59_nondegenerate.result listRule59_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule59_nondegenerate])
  have gm := hc (.gt (.var "m") (.int 3)) (by simp [listRule59_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule59_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule59_nondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 3 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule59_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec113_toInt?_two] at hA
  have hD : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 4 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule59_nondegenerate.body →
      (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule59_nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hk0, hq0, Toolkit.integrationRec113_toInt?_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule59_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [listRule59_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hA]
  · simp only [listRule59_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 4) * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule59_nondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule59_nondegenerate, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule59_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule59_nondegenerate.result) =
        fun w => -1 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + env "d" ^ 2 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule59_nondegenerate, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 4) * (env "f" * t) ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 4) (n := ((4 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.integrationRec113_zpow_succ_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 4) = Ek
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi1224r60Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule60_nondegenerate.conditions listRule60_nondegenerate.body listRule60_nondegenerate.result listRule60_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule60_nondegenerate])
  have gm := hc (.gt (.var "m") (.int 3)) (by simp [listRule60_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule60_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule60_nondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 3 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule60_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec113_toInt?_two] at hA
  have hD : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 4) = some (k - 4) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 4 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule60_nondegenerate.body →
      (env "a" + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule60_nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hk0, hq0, Toolkit.integrationRec113_toInt?_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule60_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [listRule60_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hA]
  · simp only [listRule60_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 4) * (env "d" + -1 * env "e" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 4) * (env "a" + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule60_nondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule60_nondegenerate, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule60_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule60_nondegenerate.result) =
        fun w => -1 * env "a" * env "f" ^ 4 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + env "d" ^ 2 * env "f" ^ 4 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule60_nondegenerate, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 4) * (env "f" * t) ^ (4 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 4) (n := ((4 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.integrationRec113_zpow_succ_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 4) = Ek
    generalize (env "a" + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi1224r61Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule61_nondegenerate.conditions listRule61_nondegenerate.body listRule61_nondegenerate.result listRule61_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule61_nondegenerate])
  have gm := hc (.gt (.var "m") (.int 1)) (by simp [listRule61_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule61_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule61_nondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule61_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec113_toInt?_two] at hA
  have hD : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 2 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule61_nondegenerate.body →
      (env "a" + env "b" * w ^ 2 + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule61_nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hk0, hq0, Toolkit.integrationRec113_toInt?_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule61_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [listRule61_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hA]
  · simp only [listRule61_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 2) * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule61_nondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule61_nondegenerate, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule61_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule61_nondegenerate.result) =
        fun w => env "f" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * env "e" * env "f" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule61_nondegenerate, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 2) * (env "f" * t) ^ (2 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 2) (n := ((2 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.integrationRec113_zpow_succ_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 2) = Ek
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem rubi1224r62Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule62_nondegenerate.conditions listRule62_nondegenerate.body listRule62_nondegenerate.result listRule62_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule62_nondegenerate])
  have gm := hc (.gt (.var "m") (.int 1)) (by simp [listRule62_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [listRule62_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [listRule62_nondegenerate, Defined, eval, hk_m, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by push_cast; simpa using gp)
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by push_cast; simpa using gm)
  have hA := hc (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [listRule62_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec113_toInt?_two] at hA
  have hD : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 ≠ 0 := by
    intro h0; apply hA; linear_combination h0
  have em : I.toInt? (env "m" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em' : I.toInt? (env "m" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em'' : I.toInt? (env "m" - 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hks : ¬ k - 2 < 0 := by omega
  have hq0 : q < 0 := by omega
  have hq1 : q + 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) listRule62_nondegenerate.body →
      (env "a" + env "c" * w ^ 4) ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule62_nondegenerate, Defined, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hk0, hq0, Toolkit.integrationRec113_toInt?_neg_one] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1 hq0, h.2⟩ | exact ⟨h.1 hq0, h.2⟩ | exact ⟨h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule62_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_p, em, em', em'', ep, hks, hq0, hq1, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one, h1, h2]
  · exact Eventually.of_forall fun w => by
      simp [listRule62_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, hA]
  · simp only [listRule62_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hP0, hE0⟩ := hBody t hF.self_of_nhds
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 2) * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ q) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_p, em, em', em'', Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k - 2) * (env "a" + env "c" * t ^ 4) ^ (q + 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_p, em, em', em'', ep, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule62_nondegenerate.body = (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule62_nondegenerate, eval, hk_m, hk_p, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, Toolkit.integrationRec113_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule62_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule62_nondegenerate.result) =
        fun w => env "f" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * env "e" * env "f" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule62_nondegenerate, eval, recEnv, Toolkit.integrationRec113_toInt?_neg_one, Toolkit.integrationRec113_toInt?_two, Toolkit.integrationRec113_toInt?_four, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hsplit : (env "f" * t) ^ k = (env "f" * t) ^ (k - 2) * (env "f" * t) ^ (2 : ℕ) := by
      rw [← zpow_natCast, ← zpow_add' (a := env "f" * t) (m := k - 2) (n := ((2 : ℕ) : ℤ)) (Or.inr (Or.inl (by omega)))]; congr 1; push_cast; ring
    rw [hsplit, Toolkit.integrationRec113_zpow_succ_of _ (q) (Or.inl hP0)]
    generalize (env "f" * t) ^ (k - 2) = Ek
    generalize (env "a" + env "c" * t ^ 4) ^ q = Qp
    generalize hDe : (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) = Dd at hD ⊢
    field_simp
    subst hDe
    ring

theorem listRule59_nondegenerate_real : listRule59_nondegenerate.Holds .real := rubi1224r59Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule59_nondegenerate_complex : listRule59_nondegenerate.Holds .complex := rubi1224r59Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem listRule60_nondegenerate_real : listRule60_nondegenerate.Holds .real := rubi1224r60Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule60_nondegenerate_complex : listRule60_nondegenerate.Holds .complex := rubi1224r60Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem listRule61_nondegenerate_real : listRule61_nondegenerate.Holds .real := rubi1224r61Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule61_nondegenerate_complex : listRule61_nondegenerate.Holds .complex := rubi1224r61Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem listRule62_nondegenerate_real : listRule62_nondegenerate.Holds .real := rubi1224r62Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule62_nondegenerate_complex : listRule62_nondegenerate.Holds .complex := rubi1224r62Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r57_counterexample_real and rubi1224r57_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem listRule57_counterexample_real : ¬ listRule57.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule57.conditions listRule57.body listRule57.result listRule57.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule57, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule57, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule57.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule57, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule57, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r57_counterexample_real and rubi1224r57_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem listRule57_counterexample_complex : ¬ listRule57.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule57.conditions listRule57.body listRule57.result listRule57.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule57, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule57, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule57.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -1 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule57, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule57, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r58_counterexample_real and rubi1224r58_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem listRule58_counterexample_real : ¬ listRule58.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule58.conditions listRule58.body listRule58.result listRule58.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule58, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule58, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule58.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule58, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule58, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -1, c = 1, e = -1, f = 1, m = -1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r58_counterexample_real and rubi1224r58_counterexample_complex). The isolated converted rule needs an additional condition that this migration does not add. -/
theorem listRule58_counterexample_complex : ¬ listRule58.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule58.conditions listRule58.body listRule58.result listRule58.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule58, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule58, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule58.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -1 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule58, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule58, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, b = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r55_counterexample_real and rubi1224r55_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule55_counterexample_real : ¬ listRule55.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule55.conditions listRule55.body listRule55.result listRule55.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule55, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule55, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule55.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule55, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule55, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, b = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r55_counterexample_real and rubi1224r55_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule55_counterexample_complex : ¬ listRule55.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule55.conditions listRule55.body listRule55.result listRule55.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule55, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule55, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule55.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "e" ∨ s = "m" then -3 else if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule55, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule55, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r56_counterexample_real and rubi1224r56_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule56_counterexample_real : ¬ listRule56.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule56.conditions listRule56.body listRule56.result listRule56.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule56, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule56, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule56.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule56, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule56, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r56_counterexample_real and rubi1224r56_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule56_counterexample_complex : ¬ listRule56.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule56.conditions listRule56.body listRule56.result listRule56.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule56, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule56, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule56.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule56, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule56, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = -2, e = 3, f = -2, m = 3, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r59_counterexample_real and rubi1224r59_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule59_counterexample_real : ¬ listRule59.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule59.conditions listRule59.body listRule59.result listRule59.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 3 else 0) (1 : ℝ) (by simp [listRule59, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule59, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule59.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 3 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule59, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule59, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = -2, e = 3, f = -2, m = 3, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r59_counterexample_real and rubi1224r59_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule59_counterexample_complex : ¬ listRule59.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule59.conditions listRule59.body listRule59.result listRule59.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 3 else 0) (1 : ℂ) (by simp [listRule59, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule59, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule59.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 3 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule59, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule59, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -2, d = 3, f = -2, m = 3, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1224r60_counterexample_real and rubi1224r60_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule60_counterexample_real : ¬ listRule60.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule60.conditions listRule60.body listRule60.result listRule60.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 3 else 0) (1 : ℝ) (by simp [listRule60, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule60, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule60.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 3 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule60, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule60, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -2, d = 3, f = -2, m = 3, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1224r60_counterexample_real and rubi1224r60_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule60_counterexample_complex : ¬ listRule60.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule60.conditions listRule60.body listRule60.result listRule60.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 3 else 0) (1 : ℂ) (by simp [listRule60, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule60, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule60.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 3 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule60, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule60, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = -2, e = 1, f = -2, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r61_counterexample_real and rubi1224r61_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule61_counterexample_real : ¬ listRule61.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule61.conditions listRule61.body listRule61.result listRule61.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [listRule61, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [listRule61, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule61.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule61, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule61, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at b = -2, e = 1, f = -2, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r61_counterexample_real and rubi1224r61_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule61_counterexample_complex : ¬ listRule61.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule61.conditions listRule61.body listRule61.result listRule61.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [listRule61, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [listRule61, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule61.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "b" ∨ s = "f" ∨ s = "p" then -2 else if s = "e" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule61, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule61, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -2, d = 1, f = -2, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1224r62_counterexample_real and rubi1224r62_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule62_counterexample_real : ¬ listRule62.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule62.conditions listRule62.body listRule62.result listRule62.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 1 else 0) (1 : ℝ) (by simp [listRule62, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule62, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule62.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule62, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule62, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = -2, d = 1, f = -2, m = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1224r62_counterexample_real and rubi1224r62_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule62_counterexample_complex : ¬ listRule62.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule62.conditions listRule62.body listRule62.result listRule62.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 1 else 0) (1 : ℂ) (by simp [listRule62, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule62, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule62.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "f" ∨ s = "p" then -2 else if s = "d" ∨ s = "m" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule62, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule62, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.4 #55**: partial fractions in `x²` with the converted conditions. -/
theorem rubi1224r55Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule55_nondegenerate.conditions listRule55_nondegenerate.body listRule55_nondegenerate.result listRule55_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "d") (.int 2)) (.int 0)) (by simp [listRule55_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two] using h
  have hW2 : (env "d" ^ 2 * env "f" ^ 4) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)) (by simp [listRule55_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [listRule55_nondegenerate])
  have hgm := hc (.gt (.int (-2)) (.var "m")) (by simp [listRule55_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule55_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule55_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-2 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < -2 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 4) = some (k + 4) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule55_nondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule55_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule55_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [listRule55_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [listRule55_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 4) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule55_nondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule55_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule55_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule55_nondegenerate.result) =
        fun w => 1 * (env "d" ^ 2)⁻¹ * Φ "I1" w + (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule55_nondegenerate, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) := by
      rw [← Toolkit.integrationRec54_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 4) = (env "f" * t) ^ k * (env "f" * t) ^ 4 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : env "d" ^ 2 * (env "d" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : (env "d" ^ 2 * env "f" ^ 4) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize (env "d" ^ 2)⁻¹ = u1 at hu1 ⊢
    generalize ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(1) * u1 * (env "a" * env "d" + (env "b" * env "d" + -1 * env "a" * env "e") * t ^ 2)) * hB +
      ((env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * Bi - (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * t ^ 4 * Bi * env "f" ^ 4 * u2) * hu1 +
      ((env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2) * t ^ 4 * Bi * u1) * hu2)

theorem listRule55_nondegenerate_real : listRule55_nondegenerate.Holds .real :=
  rubi1224r55Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule55_nondegenerate_complex : listRule55_nondegenerate.Holds .complex :=
  rubi1224r55Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.2.2.4 #56**: partial fractions in `x²` with the converted conditions. -/
theorem rubi1224r56Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule56_nondegenerate.conditions listRule56_nondegenerate.body listRule56_nondegenerate.result listRule56_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "d") (.int 2)) (.int 0)) (by simp [listRule56_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two] using h
  have hW2 : (env "d" ^ 2 * env "f" ^ 4) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)) (by simp [listRule56_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [listRule56_nondegenerate])
  have hgm := hc (.gt (.int (-2)) (.var "m")) (by simp [listRule56_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule56_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule56_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-2 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < -2 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 4) = some (k + 4) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule56_nondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule56_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule56_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [listRule56_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [listRule56_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + -1 * env "e" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 4) * (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule56_nondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule56_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule56_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule56_nondegenerate.result) =
        fun w => env "a" * (env "d" ^ 2)⁻¹ * Φ "I1" w + (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule56_nondegenerate, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "c" * t ^ 4) ^ q = (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "c" * t ^ 4) := by
      rw [← Toolkit.integrationRec54_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 4) = (env "f" * t) ^ k * (env "f" * t) ^ 4 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : env "d" ^ 2 * (env "d" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : (env "d" ^ 2 * env "f" ^ 4) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize (env "d" ^ 2)⁻¹ = u1 at hu1 ⊢
    generalize ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(env "a") * u1 * (env "d" + -1 * env "e" * t ^ 2)) * hB +
      ((env "a" + env "c" * t ^ 4) * Bi - (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * t ^ 4 * Bi * env "f" ^ 4 * u2) * hu1 +
      ((env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * t ^ 4 * Bi * u1) * hu2)

theorem listRule56_nondegenerate_real : listRule56_nondegenerate.Holds .real :=
  rubi1224r56Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule56_nondegenerate_complex : listRule56_nondegenerate.Holds .complex :=
  rubi1224r56Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.2.2.4 #57**: partial fractions in `x²` with the converted conditions. -/
theorem rubi1224r57Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule57_nondegenerate.conditions listRule57_nondegenerate.body listRule57_nondegenerate.result listRule57_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "d" * env "e") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "e")) (.int 0)) (by simp [listRule57_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two] using h
  have hW2 : ((env "d" * env "e") * env "f" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [listRule57_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [listRule57_nondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [listRule57_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule57_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule57_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < 0 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule57_nondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule57_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule57_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [listRule57_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [listRule57_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 2) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule57_nondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule57_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule57_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule57_nondegenerate.result) =
        fun w => 1 * ((env "d" * env "e"))⁻¹ * Φ "I1" w + (-1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule57_nondegenerate, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ q = (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) := by
      rw [← Toolkit.integrationRec54_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 2) = (env "f" * t) ^ k * (env "f" * t) ^ 2 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : (env "d" * env "e") * ((env "d" * env "e"))⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : ((env "d" * env "e") * env "f" ^ 2) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize ((env "d" * env "e"))⁻¹ = u1 at hu1 ⊢
    generalize (((env "d" * env "e") * env "f" ^ 2))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(1) * u1 * (env "a" * env "e" + env "c" * env "d" * t ^ 2)) * hB +
      ((env "a" + env "b" * t ^ 2 + env "c" * t ^ 4) * Bi - (-1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * env "f" ^ 2 * u2) * hu1 +
      ((-1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * u1) * hu2)

theorem listRule57_nondegenerate_real : listRule57_nondegenerate.Holds .real :=
  rubi1224r57Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule57_nondegenerate_complex : listRule57_nondegenerate.Holds .complex :=
  rubi1224r57Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.2.2.4 #58**: partial fractions in `x²` with the converted conditions. -/
theorem rubi1224r58Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule58_nondegenerate.conditions listRule58_nondegenerate.body listRule58_nondegenerate.result listRule58_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "d" * env "e") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "e")) (.int 0)) (by simp [listRule58_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two] using h
  have hW2 : ((env "d" * env "e") * env "f" ^ 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [listRule58_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [listRule58_nondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [listRule58_nondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule58_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule58_nondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < 0 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule58_nondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [listRule58_nondegenerate, Defined, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule58_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [listRule58_nondegenerate, Defined, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [listRule58_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "a" * env "e" + env "c" * env "d" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule58_nondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [listRule58_nondegenerate, eval, hkm, hkp, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four, Toolkit.integrationRec54_toInt?_neg_one]
    have hfun : (fun w => eval I (recEnv env (listRule58_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule58_nondegenerate.result) =
        fun w => 1 * ((env "d" * env "e"))⁻¹ * Φ "I1" w + (-1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ * Φ "I2" w := by
      funext w
      simp [listRule58_nondegenerate, eval, recEnv, Toolkit.integrationRec54_toInt?_neg_one, Toolkit.integrationRec54_toInt?_two, Toolkit.integrationRec54_toInt?_four]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "c" * t ^ 4) ^ q = (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "c" * t ^ 4) := by
      rw [← Toolkit.integrationRec54_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 2) = (env "f" * t) ^ k * (env "f" * t) ^ 2 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : (env "d" * env "e") * ((env "d" * env "e"))⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : ((env "d" * env "e") * env "f" ^ 2) * (((env "d" * env "e") * env "f" ^ 2))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize ((env "d" * env "e"))⁻¹ = u1 at hu1 ⊢
    generalize (((env "d" * env "e") * env "f" ^ 2))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(1) * u1 * (env "a" * env "e" + env "c" * env "d" * t ^ 2)) * hB +
      ((env "a" + env "c" * t ^ 4) * Bi - (-1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * env "f" ^ 2 * u2) * hu1 +
      ((-1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)) * t ^ 2 * Bi * u1) * hu2)

theorem listRule58_nondegenerate_real : listRule58_nondegenerate.Holds .real :=
  rubi1224r58Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule58_nondegenerate_complex : listRule58_nondegenerate.Holds .complex :=
  rubi1224r58Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #63: splitting into two integrals. -/
theorem rubi1224r63_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule63.conditions
      listRule63.body listRule63.result
      listRule63.integrals := by
  intro env hcs t hF
  simp [listRule63, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, ⟨hn3, ho1⟩, he1⟩ := hcs
  have hn3 := K.ne_of_closed_neg_one hn3
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem listRule63_fractional_real : listRule63.HoldsF .real :=
  rubi1224r63_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule63_fractional_complex : listRule63.HoldsF .complex :=
  rubi1224r63_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.4 #64: splitting into two integrals. -/
theorem rubi1224r64_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule64.conditions
      listRule64.body listRule64.result
      listRule64.integrals := by
  intro env hcs t hF
  simp [listRule64, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem listRule64_fractional_real : listRule64.HoldsF .real :=
  rubi1224r64_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule64_fractional_complex : listRule64.HoldsF .complex :=
  rubi1224r64_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.4 #65: splitting into two integrals. -/
theorem rubi1224r65_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule65.conditions
      listRule65.body listRule65.result
      listRule65.integrals := by
  intro env hcs t hF
  simp [listRule65, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ⟨hn2, ho1⟩, he1⟩ := hcs
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2 + c * x ^ 4) 2 = 0 ∨ P.powDefined
    (I.root (a + b * x ^ 2 + c * x ^ 4) 2) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem listRule65_fractional_real : listRule65.HoldsF .real :=
  rubi1224r65_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule65_fractional_complex : listRule65.HoldsF .complex :=
  rubi1224r65_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 1.2.2.4 #66: splitting into two integrals. -/
theorem rubi1224r66_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" listRule66.conditions
      listRule66.body listRule66.result
      listRule66.integrals := by
  intro env hcs t hF
  simp [listRule66, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, ho1⟩, he1⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have ho1n := oc.ne _ _ ho1
  have hba2 := ic.root_sq _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + c * x ^ 4) 2 = 0 ∨ P.powDefined (I.root (a + c * x ^ 4) 2)
    (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize I.root (a + c * t ^ 4) 2 = z1 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

theorem listRule66_fractional_real : listRule66.HoldsF .real :=
  rubi1224r66_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem listRule66_fractional_complex : listRule66.HoldsF .complex :=
  rubi1224r66_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.4 #90: partial fractions in `x²`. -/
theorem listRule90_fractional_real : listRule90.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule90.conditions
    listRule90.body listRule90.result
      listRule90.integrals
  intro env hcs t hF
  simp [listRule90, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, -, ⟨ha, hl⟩, hD⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (S1_2_2.ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := S1_2_2.ne_of id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + b * t ^ 2 + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  generalize hX : c * d ^ 2 + -(a * e ^ 2) = X at *
  field_simp
  linear_combination t ^ 2 * hX - d ^ 2 * t ^ 2 * hc

/-- 1.2.2.4 #91: partial fractions in `x²`. -/
theorem listRule91_fractional_real : listRule91.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule91.conditions
    listRule91.body listRule91.result
      listRule91.integrals
  intro env hcs t hF
  simp [listRule91, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [S1_2_2.pow4, S1_2_2.def_r, S1_2_2.lt_r, S1_2_2.root_r, S1_2_2.rootDef_r] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ⟨ha, hl⟩, hD⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, d + e * x ^ 2 ≠ 0 ∧ √(a + c * x ^ 4) ≠ 0 :=
    h2.mono fun x h => mul_ne_zero_iff.1 (S1_2_2.ne_of (fun h => mul_ne_zero h.1 h.2) h)
  have a0 : a ≠ 0 := S1_2_2.ne_of id ha
  have q2 := Real.sq_sqrt hl.le
  have hc : c = a * √(c * a⁻¹) ^ 2 := by
    rw [q2]
    field_simp
  refine ⟨⟨⟨h1, hp.mono fun x h => Or.inl h.2⟩, ⟨Or.inl a0, hl.le⟩, h1, h2⟩,
    fun Φ i1 i2 => ⟨⟨⟨Or.inl a0, hl.le⟩, Or.inl hD⟩, ?_⟩⟩
  obtain ⟨d0, s0⟩ := hp.self_of_nhds
  refine ((i1.const_mul _).fun_neg.fun_add (i2.const_mul _)).congr_deriv ?_
  generalize √(a + c * t ^ 4) = S at *
  clear q2
  generalize √(c * a⁻¹) = q at *
  generalize hX : c * d ^ 2 + -(a * e ^ 2) = X at *
  field_simp
  linear_combination t ^ 2 * hX - d ^ 2 * t ^ 2 * hc

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #55: one division step by `d + e x^2`. -/
theorem rubi1224r55Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule55_nondegenerate.conditions
      listRule55_nondegenerate.body
      listRule55_nondegenerate.result listRule55_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule55_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem listRule55_nondegenerate_fractional_real : listRule55_nondegenerate.HoldsF .real :=
  rubi1224r55Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule55_nondegenerate_fractional_complex : listRule55_nondegenerate.HoldsF .complex :=
  rubi1224r55Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #56: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi1224r56Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule56_nondegenerate.conditions
      listRule56_nondegenerate.body
      listRule56_nondegenerate.result listRule56_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule56_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (a * (d ^ 2)⁻¹)).add (h2.const_mul
    ((c * d ^ 2 + a * e ^ 2) * (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem listRule56_nondegenerate_fractional_real : listRule56_nondegenerate.HoldsF .real :=
  rubi1224r56Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule56_nondegenerate_fractional_complex : listRule56_nondegenerate.HoldsF .complex :=
  rubi1224r56Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #57: one division step by `d + e x^2`. -/
theorem rubi1224r57Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule57_nondegenerate.conditions
      listRule57_nondegenerate.body
      listRule57_nondegenerate.result listRule57_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule57_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hd, he⟩, hf2⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem listRule57_nondegenerate_fractional_real : listRule57_nondegenerate.HoldsF .real :=
  rubi1224r57Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule57_nondegenerate_fractional_complex : listRule57_nondegenerate.HoldsF .complex :=
  rubi1224r57Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #58: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi1224r58Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule58_nondegenerate.conditions
      listRule58_nondegenerate.body
      listRule58_nondegenerate.result listRule58_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule58_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hd, he⟩, hf2⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem listRule58_nondegenerate_fractional_real : listRule58_nondegenerate.HoldsF .real :=
  rubi1224r58Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule58_nondegenerate_fractional_complex : listRule58_nondegenerate.HoldsF .complex :=
  rubi1224r58Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #59: one division step by `d + e x^2`. -/
theorem rubi1224r59Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule59_nondegenerate.conditions
      listRule59_nondegenerate.body
      listRule59_nondegenerate.result listRule59_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule59_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem listRule59_nondegenerate_fractional_real : listRule59_nondegenerate.HoldsF .real :=
  rubi1224r59Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule59_nondegenerate_fractional_complex : listRule59_nondegenerate.HoldsF .complex :=
  rubi1224r59Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #60: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi1224r60Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule60_nondegenerate.conditions
      listRule60_nondegenerate.body
      listRule60_nondegenerate.result listRule60_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule60_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (-(a * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹))).add
    (h2.const_mul (d ^ 2 * f ^ 4 * (c * d ^ 2 + a * e ^ 2)⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-4) hX0 (show m + -4 = m + ((-4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem listRule60_nondegenerate_fractional_real : listRule60_nondegenerate.HoldsF .real :=
  rubi1224r60Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule60_nondegenerate_fractional_complex : listRule60_nondegenerate.HoldsF .complex :=
  rubi1224r60Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #61: one division step by `d + e x^2`. -/
theorem rubi1224r61Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule61_nondegenerate.conditions
      listRule61_nondegenerate.body
      listRule61_nondegenerate.result listRule61_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule61_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem listRule61_nondegenerate_fractional_real : listRule61_nondegenerate.HoldsF .real :=
  rubi1224r61Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule61_nondegenerate_fractional_complex : listRule61_nondegenerate.HoldsF .complex :=
  rubi1224r61Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #62: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi1224r62Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule62_nondegenerate.conditions
      listRule62_nondegenerate.body
      listRule62_nondegenerate.result listRule62_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule62_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hr, -⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_of_closed_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem listRule62_nondegenerate_fractional_real : listRule62_nondegenerate.HoldsF .real :=
  rubi1224r62Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule62_nondegenerate_fractional_complex : listRule62_nondegenerate.HoldsF .complex :=
  rubi1224r62Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_2_2_4
