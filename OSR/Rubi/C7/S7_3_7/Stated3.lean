module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.7 Miscellaneous inverse hyperbolic tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.4 #67 -/
def rule69 : CRule where
  id := "integration.rubi_7_3_4_misc_r67"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args [(.var "x")]))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.fn "u" (.args [(.var "x")])))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207693
  description := "RUBI 7.3.4 #67"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:67" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#67"

/-- The heads `rule69` uses, with their registered meanings. -/
noncomputable def rule69.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.3.4 #68 -/
def rule70 : CRule where
  id := "integration.rubi_7_3_4_r68"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207694
  description := "RUBI 7.3.4 #68"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:68" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#68"

/-- The heads `rule70` uses, with their registered meanings. -/
noncomputable def rule70.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S7_3_7
