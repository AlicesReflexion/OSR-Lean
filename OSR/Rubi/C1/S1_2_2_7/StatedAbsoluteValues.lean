module

public import OSR.Toolkit.Statements
public import OSR.HeadSemantics
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.2.7: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.7 #9 with absolute values: |A + B x²| and |a/A + c x²/B| -/
def rule9_corrected : CRule where
  id := "integration.release4173_1_2_2_7_r9_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int (2))))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A")) (.var "B"))) (.app2 .mul (.var "a") (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 2257
  description := "Integrate the release rule as printed under its source conditions., with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.2.2.7 #10 with absolute values: |A + B x²| and |a/A + c x²/B| -/
def rule10_corrected : CRule where
  id := "integration.release4173_1_2_2_7_r10_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int (2))))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  independent := ["A", "B", "a", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 2258
  description := "Integrate the release rule as printed under its source conditions., with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.2.2.7 #5 with absolute values: |d + e x²| and |a/d + c x²/e| -/
def listRule5_corrected : CRule where
  id := "integration.rubi_1_2_2_7_r5_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202633
  description := "RUBI 1.2.2.7 #5, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#5"

/-- The heads of `listRule5_corrected`. -/
noncomputable def listRule5_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.2.2.7 #6 with absolute values: |d + e x²| and |a/d + c x²/e| -/
def listRule6_corrected : CRule where
  id := "integration.rubi_1_2_2_7_r6_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "e") (.int (-1)))))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202634
  description := "RUBI 1.2.2.7 #6, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#6"

/-- The heads of `listRule6_corrected`. -/
noncomputable def listRule6_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.2.2.7 #13 with absolute values: |A + B x²| and |a/A + c x²/B| -/
def listRule13_corrected : CRule where
  id := "integration.rubi_1_2_2_7_r13_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A")) (.var "B"))) (.app2 .mul (.var "a") (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 11981
  description := "RUBI 1.2.2.7 #13, with absolute values"
  provenance := Toolkit.Statements.Helpers.integrationRec166_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#13"

/-- RUBI 1.2.2.7 #14 with absolute values: |A + B x²| and |a/A + c x²/B| -/
def listRule14_corrected : CRule where
  id := "integration.rubi_1_2_2_7_r14_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.var "a") (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1)))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "A", "B"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 9513
  description := "RUBI 1.2.2.7 #14, with absolute values"
  provenance := Toolkit.Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:14" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#14"

end OSR.Rubi.S1_2_2_7
