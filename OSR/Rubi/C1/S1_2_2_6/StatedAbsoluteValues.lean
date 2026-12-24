module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-!
# Rubi section 1.2.2.6: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_2_2_6

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.6 #4 with absolute values: |b + 2 c x²| -/
def listRule4_corrected : CRule where
  id := "integration.rubi_1_2_2_6_r4_corrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["d", "m", "a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202571
  description := "RUBI 1.2.2.6 #4, with absolute values"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:4" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m#4"

/-- The heads of `listRule4_corrected`. -/
noncomputable def listRule4_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_2_2_6
