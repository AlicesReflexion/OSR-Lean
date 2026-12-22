module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.7 F^(c (a+b x)) hyper(d+e x)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S6_7_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.7 #34 -/
def rule36 : CRule where
  id := "integration.rubi_6_7_7_r34"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))])) (.var "n"))))]
  independent := ["F", "c", "u0", "u1", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206830
  description := "RUBI 6.7.7 #34"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:34" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#34"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := []

/-- RUBI 6.7.7 #39 -/
def rule45 : CRule where
  id := "integration.rubi_6_7_7_r39"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.fn "G" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "m"))) (.pow (.fn "H" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.pow (.fn "G" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "m")) (.pow (.fn "H" (.args [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))])) (.var "n")))))]
  independent := ["F", "c", "a", "b", "d", "e", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206837
  description := "RUBI 6.7.7 #39"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:39" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#39"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S6_7_7
