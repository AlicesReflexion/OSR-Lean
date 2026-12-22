module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.PolyLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.4 u (a+b arctanh(c x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.1 #33 -/
def rule19 : CRule where
  id := "integration.rubi_7_3_1_r33"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:33"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207362
  description := "RUBI 7.3.1 #33"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:33" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#33"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := []

/-- RUBI 7.3.1 #34 -/
def rule20 : CRule where
  id := "integration.rubi_7_3_1_r34"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:34"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.int (-1))))
  result := (.app2 .mul (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207363
  description := "RUBI 7.3.1 #34"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:34" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#34"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #113 -/
def rule113 : CRule where
  id := "integration.release4173_7_3_4_r113"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:113"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.nint (.var "q"))) (.ge (.var "q") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207456
  description := "Rubi 4.17.3.0 7.3.4 #113"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#113"

/-- The heads `rule113` uses, with their registered meanings. -/
noncomputable def rule113.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 7.3.4 #114 -/
def rule114 : CRule where
  id := "integration.release4173_7_3_4_r114"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:114"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.nint (.var "q"))) (.ge (.var "q") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207457
  description := "Rubi 4.17.3.0 7.3.4 #114"
  provenance := release "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#114"

/-- The heads `rule114` uses, with their registered meanings. -/
noncomputable def rule114.heads : List OSR.HeadSem := []

/-- RUBI 7.3.1 #131 -/
def rule123 : CRule where
  id := "integration.rubi_7_3_1_r131"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:131"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207466
  description := "RUBI 7.3.1 #131"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:131" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#131"

/-- The heads `rule123` uses, with their registered meanings. -/
noncomputable def rule123.heads : List OSR.HeadSem := [OSR.Heads.agree]

/-- RUBI 7.3.1 #132 -/
def rule124 : CRule where
  id := "integration.rubi_7_3_1_r132"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:132"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207467
  description := "RUBI 7.3.1 #132"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:132" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#132"

/-- The heads `rule124` uses, with their registered meanings. -/
noncomputable def rule124.heads : List OSR.HeadSem := [OSR.Heads.agree]

/-- RUBI 7.3.1 #133 -/
def rule125 : CRule where
  id := "integration.rubi_7_3_1_r133"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:133"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207468
  description := "RUBI 7.3.1 #133"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:133" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#133"

/-- The heads `rule125` uses, with their registered meanings. -/
noncomputable def rule125.heads : List OSR.HeadSem := [OSR.Heads.agree]

/-- RUBI 7.3.1 #134 -/
def rule126 : CRule where
  id := "integration.rubi_7_3_1_r134"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:134"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207469
  description := "RUBI 7.3.1 #134"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:134" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#134"

/-- The heads `rule126` uses, with their registered meanings. -/
noncomputable def rule126.heads : List OSR.HeadSem := [OSR.Heads.agree]

/-- RUBI 7.3.1 #137 -/
def rule129 : CRule where
  id := "integration.rubi_7_3_1_r137"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:137"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207472
  description := "RUBI 7.3.1 #137"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:137" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#137"

/-- The heads `rule129` uses, with their registered meanings. -/
noncomputable def rule129.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #138 -/
def rule130 : CRule where
  id := "integration.rubi_7_3_1_r138"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:138"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207473
  description := "RUBI 7.3.1 #138"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:138" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#138"

/-- The heads `rule130` uses, with their registered meanings. -/
noncomputable def rule130.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #139 -/
def rule131 : CRule where
  id := "integration.rubi_7_3_1_r139"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:139"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207474
  description := "RUBI 7.3.1 #139"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:139" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#139"

/-- The heads `rule131` uses, with their registered meanings. -/
noncomputable def rule131.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #140 -/
def rule132 : CRule where
  id := "integration.rubi_7_3_1_r140"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:140"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.fn "u" (.args [(.var "x")])))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")])))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207475
  description := "RUBI 7.3.1 #140"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:140" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#140"

/-- The heads `rule132` uses, with their registered meanings. -/
noncomputable def rule132.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #141 -/
def rule133 : CRule where
  id := "integration.rubi_7_3_1_r141"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:141"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207476
  description := "RUBI 7.3.1 #141"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:141" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#141"

/-- The heads `rule133` uses, with their registered meanings. -/
noncomputable def rule133.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #142 -/
def rule134 : CRule where
  id := "integration.rubi_7_3_1_r142"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:142"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207477
  description := "RUBI 7.3.1 #142"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:142" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#142"

/-- The heads `rule134` uses, with their registered meanings. -/
noncomputable def rule134.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #143 -/
def rule135 : CRule where
  id := "integration.rubi_7_3_1_r143"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:143"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207478
  description := "RUBI 7.3.1 #143"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:143" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#143"

/-- The heads `rule135` uses, with their registered meanings. -/
noncomputable def rule135.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.1 #144 -/
def rule136 : CRule where
  id := "integration.rubi_7_3_1_r144"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:144"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "k") (.int 1)), (.fn "u" (.args [(.var "x")]))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "k", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .add (.pow (.fn "u" (.args [(.var "x")])) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1))))) (.int 2)))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 207479
  description := "RUBI 7.3.1 #144"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:144" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#144"

/-- The heads `rule136` uses, with their registered meanings. -/
noncomputable def rule136.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.agree, OSR.Heads.differentiable]

/-- RUBI 7.3.4 #154 -/
def listRule154 : CRule where
  id := "integration.rubi_7_3_4_r154"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:154"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.nint (.var "q"))) (.ge (.var "q") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207513
  description := "RUBI 7.3.4 #154"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:154" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#154"

/-- The heads `listRule154` uses, with their registered meanings. -/
noncomputable def listRule154.heads : List OSR.HeadSem := []

/-- RUBI 7.3.4 #155 -/
def listRule155 : CRule where
  id := "integration.rubi_7_3_4_r155"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:155"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "q")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "q") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "q") (.int 0)) (.nint (.var "q"))) (.ge (.var "q") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)))) (.nint (.var "q"))) (.ge (.var "q") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207514
  description := "RUBI 7.3.4 #155"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:155" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#155"

/-- The heads `listRule155` uses, with their registered meanings. -/
noncomputable def listRule155.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S7_3_4
