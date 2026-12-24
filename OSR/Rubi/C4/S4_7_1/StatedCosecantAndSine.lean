module

public import OSR.Rubi.C4.S4_7_1.Stated

@[expose] public section

/-!
# Rubi section 4.7.1: the corrected form of the rule for `(c csc)^m (d sin)^n`

RUBI's rule #6 has a secant and a cosine in the integrand, but a cosecant and a sine in its result.
-/

namespace OSR.Rubi.S4_7_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.1 #6 with a cosecant and a sine in the integrand -/
def rule6_corrected : CRule where
  id := "integration.rubi_4_7_1_r6_corrected"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205441
  description := "RUBI 4.7.1 #6, corrected"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#6"

/-- The heads `rule6_corrected` uses, with their registered meanings. -/
noncomputable def rule6_corrected.heads : List OSR.HeadSem := []

/-- RUBI 4.7.1 #6 with a cosecant and a sine in the integrand, over ℝ -/
def rule6_nondegenerate_corrected : CRule where
  id := "integration.rubi_4_7_1_r6_nondegenerate_corrected"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))]
  priority := 205441
  description := "RUBI 4.7.1 #6, corrected"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#6"

/-- The heads `rule6_nondegenerate_corrected` uses, with their registered meanings. -/
noncomputable def rule6_nondegenerate_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_7_1
