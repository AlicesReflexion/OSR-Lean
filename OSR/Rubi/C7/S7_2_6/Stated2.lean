module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.6 Miscellaneous inverse hyperbolic cosine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_2_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 7.2.6 #24 -/
def rule24 : CRule where
  id := "integration.release4173_7_2_6_r24"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m:24"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207261
  description := "Rubi 4.17.3.0 7.2.6 #24"
  provenance := release "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.2.6 #24 -/
def rule25 : CRule where
  id := "integration.rubi_7_2_6_r24"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:24"
  shape := .antiderivRec; x := "x"
  body := (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.fn "u" (.args [(.var "x")])))))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2)))) (.var "n")))]
  independent := ["n"]
  conditions := [.int (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "n") (.int 0)]
  priority := 207262
  description := "RUBI 7.2.6 #24"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:24" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#24"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 7.2.6 #25 -/
def rule26 : CRule where
  id := "integration.rubi_7_2_6_r25"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.fn "u" (.args [(.var "x")])) (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2)))) (.var "n"))))]
  independent := ["m", "n"]
  conditions := [.rat (.var "m"),
    .int (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 207263
  description := "RUBI 7.2.6 #25"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:25" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#25"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 7.2.6 #26 -/
def listRule26 : CRule where
  id := "integration.rubi_7_2_6_r26"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.fn "u" (.args [(.var "x")]))))) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "I2")))
  integrals := [("I1", (.fn "v" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.fn "u" (.args [(.var "x")]))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207264
  description := "RUBI 7.2.6 #26"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:26" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#26"

/-- The heads `listRule26` uses, with their registered meanings. -/
noncomputable def listRule26.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S7_2_6
