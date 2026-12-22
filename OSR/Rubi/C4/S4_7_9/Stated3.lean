module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.9 Active trig functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_7_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.9 #53 -/
def rule55 : CRule where
  id := "integration.rubi_4_7_9_r53"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205826
  description := "RUBI 4.7.9 #53"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:53" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#53"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #54 -/
def rule56 : CRule where
  id := "integration.rubi_4_7_9_r54"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205827
  description := "RUBI 4.7.9 #54"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:54" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#54"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #55 -/
def rule57 : CRule where
  id := "integration.rubi_4_7_9_r55"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205828
  description := "RUBI 4.7.9 #55"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:55" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#55"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #56 -/
def rule58 : CRule where
  id := "integration.rubi_4_7_9_r56"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205829
  description := "RUBI 4.7.9 #56"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:56" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#56"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #58 -/
def rule60 : CRule where
  id := "integration.rubi_4_7_9_r58"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:58"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205831
  description := "RUBI 4.7.9 #58"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:58" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#58"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := []

/-- RUBI 4.7.9 #59 -/
def rule61 : CRule where
  id := "integration.rubi_4_7_9_r59"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p"))) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q")))))]
  independent := ["m", "p", "q"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0)]
  priority := 205832
  description := "RUBI 4.7.9 #59"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:59" "4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions.m#59"

/-- The heads `rule61` uses, with their registered meanings. -/
noncomputable def rule61.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_7_9
