module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.5.2 Miscellaneous inverse hyperbolic secant: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_5_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.5.2 #31 -/
def rule33 : CRule where
  id := "integration.rubi_7_5_2_r31"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:31"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  priority := 207771
  description := "RUBI 7.5.2 #31"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:31" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#31"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.5.2 #32 -/
def rule34 : CRule where
  id := "integration.rubi_7_5_2_r32"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:32"
  shape := .antiderivRec; x := "x"
  body := (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  priority := 207772
  description := "RUBI 7.5.2 #32"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:32" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#32"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.5.2 #33 -/
def rule35 : CRule where
  id := "integration.rubi_7_5_2_r33"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.fn "u" (.args [(.var "x")]))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207773
  description := "RUBI 7.5.2 #33"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:33" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#33"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 7.5.2 #34 -/
def rule36 : CRule where
  id := "integration.rubi_7_5_2_r34"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.fn "u" (.args [(.var "x")])) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.int (-1)) (.pow (.fn "u" (.args [(.var "x")])) (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207774
  description := "RUBI 7.5.2 #34"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:34" "7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant.m#34"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S7_5_2
