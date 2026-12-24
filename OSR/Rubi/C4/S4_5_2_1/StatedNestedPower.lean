module

public import OSR.Rubi.C4.S4_5_2_1.Stated2

@[expose] public section

/-!
# Rubi section 4.5.2.1: the corrected form of a rule for `(c (d csc)^p)^n`

RUBI's rule #47 has a cosine in the integral that remains, where a cosecant is needed.
-/

namespace OSR.Rubi.S4_5_2_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.2.1 #47 with a cosecant in the integral that remains -/
def rule48_corrected : CRule where
  id := "integration.rubi_4_5_2_1_r47_corrected"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "p", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 205171
  description := "RUBI 4.5.2.1 #47, corrected"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:47" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#47"

/-- The heads `rule48_corrected` uses, with their registered meanings. -/
noncomputable def rule48_corrected.heads : List OSR.HeadSem := []

/-- RUBI 4.5.2.1 #47 with a cosecant in the integral that remains, over ℝ -/
def rule48_nondegenerate_corrected : CRule where
  id := "integration.rubi_4_5_2_1_r47_nondegenerate_corrected"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "p", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))),
    .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 205171
  description := "RUBI 4.5.2.1 #47, corrected"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:47" "4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n.m#47"

/-- The heads `rule48_nondegenerate_corrected` uses, with their registered meanings. -/
noncomputable def rule48_nondegenerate_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_2_1
