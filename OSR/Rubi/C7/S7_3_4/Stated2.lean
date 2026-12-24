module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.4 u (a+b arctanh(c x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 7.3.4 #7 -/
def rule7 : CRule where
  id := "integration.release4173_7_3_4_r7"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:7"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207352
  description := "Rubi 4.17.3.0 7.3.4 #7"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #8 -/
def rule8 : CRule where
  id := "integration.release4173_7_3_4_r8"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:8"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207353
  description := "Rubi 4.17.3.0 7.3.4 #8"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #9 -/
def rule9 : CRule where
  id := "integration.release4173_7_3_4_r9"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:9"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207354
  description := "Rubi 4.17.3.0 7.3.4 #9"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #10 -/
def rule10 : CRule where
  id := "integration.release4173_7_3_4_r10"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:10"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207355
  description := "Rubi 4.17.3.0 7.3.4 #10"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #49 -/
def rule49 : CRule where
  id := "integration.release4173_7_3_4_r49"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207392
  description := "Rubi 4.17.3.0 7.3.4 #49"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#49"

/-- The heads `rule49` uses, with their registered meanings. -/
noncomputable def rule49.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #50 -/
def rule50 : CRule where
  id := "integration.release4173_7_3_4_r50"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207393
  description := "Rubi 4.17.3.0 7.3.4 #50"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#50"

/-- The heads `rule50` uses, with their registered meanings. -/
noncomputable def rule50.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #156 -/
def rule117 : CRule where
  id := "integration.rubi_7_3_4_r156"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:156"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.gt (.var "q") (.int 0)) (.int (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207460
  description := "RUBI 7.3.4 #156"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:156" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#156"

/-- The heads `rule117` uses, with their registered meanings. -/
noncomputable def rule117.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #157 -/
def rule118 : CRule where
  id := "integration.rubi_7_3_4_r157"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:157"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.gt (.var "q") (.int 0)) (.int (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207461
  description := "RUBI 7.3.4 #157"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:157" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#157"

/-- The heads `rule118` uses, with their registered meanings. -/
noncomputable def rule118.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #156 -/
def rule156 : CRule where
  id := "integration.release4173_7_3_4_r156"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:156"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207499
  description := "Rubi 4.17.3.0 7.3.4 #156"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#156"

/-- The heads `rule156` uses, with their registered meanings. -/
noncomputable def rule156.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #157 -/
def rule157 : CRule where
  id := "integration.release4173_7_3_4_r157"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:157"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207500
  description := "Rubi 4.17.3.0 7.3.4 #157"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#157"

/-- The heads `rule157` uses, with their registered meanings. -/
noncomputable def rule157.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #158 -/
def rule158 : CRule where
  id := "integration.release4173_7_3_4_r158"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:158"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207501
  description := "Rubi 4.17.3.0 7.3.4 #158"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#158"

/-- The heads `rule158` uses, with their registered meanings. -/
noncomputable def rule158.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #159 -/
def rule159 : CRule where
  id := "integration.release4173_7_3_4_r159"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:159"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207502
  description := "Rubi 4.17.3.0 7.3.4 #159"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#159"

/-- The heads `rule159` uses, with their registered meanings. -/
noncomputable def rule159.heads : List OSR.HeadSem := []

/-- RUBI 7.3.1 #166 -/
def rule162 : CRule where
  id := "integration.rubi_7_3_1_r166"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:166"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  priority := 207505
  description := "RUBI 7.3.1 #166"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:166" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#166"

/-- The heads `rule162` uses, with their registered meanings. -/
noncomputable def rule162.heads : List OSR.HeadSem := []

/-- RUBI 7.3.1 #167 -/
def rule163 : CRule where
  id := "integration.rubi_7_3_1_r167"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:167"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  priority := 207506
  description := "RUBI 7.3.1 #167"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:167" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#167"

/-- The heads `rule163` uses, with their registered meanings. -/
noncomputable def rule163.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #148 -/
def listRule148 : CRule where
  id := "integration.rubi_7_3_4_r148"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:148"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207507
  description := "RUBI 7.3.4 #148"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:148" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#148"

/-- The heads `listRule148` uses, with their registered meanings. -/
noncomputable def listRule148.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #149 -/
def listRule149 : CRule where
  id := "integration.rubi_7_3_4_r149"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:149"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207508
  description := "RUBI 7.3.4 #149"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:149" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#149"

/-- The heads `listRule149` uses, with their registered meanings. -/
noncomputable def listRule149.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #150 -/
def listRule150 : CRule where
  id := "integration.rubi_7_3_4_r150"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:150"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207509
  description := "RUBI 7.3.4 #150"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:150" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#150"

/-- The heads `listRule150` uses, with their registered meanings. -/
noncomputable def listRule150.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #151 -/
def listRule151 : CRule where
  id := "integration.rubi_7_3_4_r151"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:151"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int (-1)),
    .int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)),
    .gt (.int 0) (.app2 .mul (.var "m") (.var "q")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207510
  description := "RUBI 7.3.4 #151"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:151" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#151"

/-- The heads `listRule151` uses, with their registered meanings. -/
noncomputable def listRule151.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #152 -/
def listRule152 : CRule where
  id := "integration.rubi_7_3_4_r152"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:152"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207511
  description := "RUBI 7.3.4 #152"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:152" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#152"

/-- The heads `listRule152` uses, with their registered meanings. -/
noncomputable def listRule152.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #153 -/
def listRule153 : CRule where
  id := "integration.rubi_7_3_4_r153"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:153"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207512
  description := "RUBI 7.3.4 #153"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:153" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#153"

/-- The heads `listRule153` uses, with their registered meanings. -/
noncomputable def listRule153.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #158 -/
def listRule158 : CRule where
  id := "integration.rubi_7_3_4_r158"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:158"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207515
  description := "RUBI 7.3.4 #158"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:158" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#158"

/-- The heads `listRule158` uses, with their registered meanings. -/
noncomputable def listRule158.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #159 -/
def listRule159 : CRule where
  id := "integration.rubi_7_3_4_r159"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:159"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207516
  description := "RUBI 7.3.4 #159"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:159" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#159"

/-- The heads `listRule159` uses, with their registered meanings. -/
noncomputable def listRule159.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #160 -/
def listRule160 : CRule where
  id := "integration.rubi_7_3_4_r160"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:160"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207517
  description := "RUBI 7.3.4 #160"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:160" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#160"

/-- The heads `listRule160` uses, with their registered meanings. -/
noncomputable def listRule160.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #161 -/
def listRule161 : CRule where
  id := "integration.rubi_7_3_4_r161"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:161"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  priority := 207518
  description := "RUBI 7.3.4 #161"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:161" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#161"

/-- The heads `listRule161` uses, with their registered meanings. -/
noncomputable def listRule161.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S7_3_4
