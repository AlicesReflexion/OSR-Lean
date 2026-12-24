module

public import OSR.Toolkit.Statements
public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.2 #5 with absolute values: |b/2 + c x| -/
def rule5_corrected : CRule where
  id := "integration.release4173_1_2_1_2_r5_corrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 201509
  description := "Rubi 4.17.3.0 1.2.1.2 #5, with absolute values"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#5"

/-- The heads of `rule5_corrected`. -/
noncomputable def rule5_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.2.1.2 #41 with absolute values: |x| and |b + c x| -/
def rule41_corrected : CRule where
  id := "integration.release4173_1_2_1_2_r41_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:41"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p"))))]
  independent := ["b", "c", "e", "m", "p"]
  conditions := []
  priority := 201544
  description := "Rubi 4.17.3.0 1.2.1.2 #41, with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#41", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.2.1.2 #19 with absolute values: |b/2 + c x| -/
def listRule19_corrected : CRule where
  id := "integration.rubi_1_2_1_2_r19_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "p")]))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.app2 .mul (.int (-2)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "c") (.int 0)]
  priority := 201604
  description := "RUBI 1.2.1.2 #19, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#19"

/-- The heads of `listRule19_corrected`. -/
noncomputable def listRule19_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.2.1.2 #47 with absolute values: |x| and |b + c x| -/
def listRule47_corrected : CRule where
  id := "integration.rubi_1_2_1_2_r47_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x")))) (.var "p"))))]
  independent := ["e", "m", "b", "c", "p"]
  conditions := [.nint (.var "p")]
  priority := 201625
  description := "RUBI 1.2.1.2 #47, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:47" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#47"

end OSR.Rubi.S1_2_1_2
