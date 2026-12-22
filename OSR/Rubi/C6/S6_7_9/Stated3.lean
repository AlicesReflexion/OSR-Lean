module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.9 Active hyperbolic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S6_7_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.9 #55 -/
def rule57 : CRule where
  id := "integration.rubi_6_7_9_r55"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206949
  description := "RUBI 6.7.9 #55"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:55" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#55"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #56 -/
def rule58 : CRule where
  id := "integration.rubi_6_7_9_r56"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206950
  description := "RUBI 6.7.9 #56"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:56" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#56"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #57 -/
def rule59 : CRule where
  id := "integration.rubi_6_7_9_r57"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:57"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sinh (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206951
  description := "RUBI 6.7.9 #57"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:57" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#57"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #58 -/
def rule60 : CRule where
  id := "integration.rubi_6_7_9_r58"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .cosh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206952
  description := "RUBI 6.7.9 #58"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:58" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#58"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #60 -/
def rule62 : CRule where
  id := "integration.rubi_6_7_9_r60"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206954
  description := "RUBI 6.7.9 #60"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:60" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#60"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := []

/-- RUBI 6.7.9 #61 -/
def rule63 : CRule where
  id := "integration.rubi_6_7_9_r61"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cosh (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 206955
  description := "RUBI 6.7.9 #61"
  provenance := migrated "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:61" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#61"

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S6_7_9
