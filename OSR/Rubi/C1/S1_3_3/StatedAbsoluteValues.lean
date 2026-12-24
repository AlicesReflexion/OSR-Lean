module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.HeadSemantics

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_3_3

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #16 with absolute values: |x| and |a + b x^(s - r)| -/
def rule21_corrected : CRule where
  id := "integration.rubi_1_3_3_r16_corrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Fx" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  independent := ["a", "r", "b", "s", "p"]
  conditions := []
  priority := 203114
  description := "RUBI 1.3.3 #16, with absolute values"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:16" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#16"

/-- The heads of `rule21_corrected`. -/
noncomputable def rule21_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #17 with absolute values: |x| and |a + b x^(s - r) + c x^(t - r)| -/
def rule22_corrected : CRule where
  id := "integration.rubi_1_3_3_r17_corrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Fx" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  independent := ["a", "r", "b", "s", "c", "t", "p"]
  conditions := []
  priority := 203115
  description := "RUBI 1.3.3 #17, with absolute values"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#17"

/-- The heads of `rule22_corrected`. -/
noncomputable def rule22_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.3.3 #18 with absolute values: |x| and |a + b x^(s - r) + c x^(t - r) + d x^(q - r)| -/
def rule23_corrected : CRule where
  id := "integration.rubi_1_3_3_r18_corrected"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "r"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "s")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "t")))) (.app2 .mul (.var "d") (.pow (.var "x") (.var "q")))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Fx" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  independent := ["a", "r", "b", "s", "c", "t", "d", "q", "p"]
  conditions := []
  priority := 203116
  description := "RUBI 1.3.3 #18, with absolute values"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:18" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#18"

/-- The heads of `rule23_corrected`. -/
noncomputable def rule23_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_3_3
