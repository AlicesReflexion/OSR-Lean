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

/-- RUBI 6.7.7 #40 -/
def rule46 : CRule where
  id := "integration.rubi_6_7_7_r40"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "n"))))]
  independent := ["F", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206838
  description := "RUBI 6.7.7 #40"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:40" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#40"

/-- The heads `rule46` uses, with their registered meanings. -/
noncomputable def rule46.heads : List OSR.HeadSem := []

/-- RUBI 6.7.7 #41 -/
def rule47 : CRule where
  id := "integration.rubi_6_7_7_r41"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:41"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n"))))]
  independent := ["F", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206839
  description := "RUBI 6.7.7 #41"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:41" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#41"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := []

/-- RUBI 6.7.7 #42 -/
def rule48 : CRule where
  id := "integration.rubi_6_7_7_r42"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "m"))) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "n")))))]
  independent := ["F", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 206840
  description := "RUBI 6.7.7 #42"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:42" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n.m#42"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S6_7_7
