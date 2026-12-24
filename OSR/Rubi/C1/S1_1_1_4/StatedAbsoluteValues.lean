module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.HeadSemantics

@[expose] public section

/-!
# Rubi section 1.1.1.4: a locally constant factor of a nested power, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_1_4

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.4 #44 with absolute values: |a + b x|, |c + d x|, |e + f x|, and |g + h x| -/
def rule46_corrected : CRule where
  id := "integration.rubi_1_1_1_4_r44_corrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:44"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "i") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.var "r"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "i") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.var "r")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "m") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "n") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.var "q") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .mul (.var "m") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.var "n") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.var "q") (.var "r")))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "m", "n", "p", "q", "r"]
  conditions := []
  priority := 5000
  description := "RUBI 1.1.1.4 #44, with absolute values"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:44" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#44"

/-- The heads of `rule46_corrected`. -/
noncomputable def rule46_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_1_4
