module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.3.7 Miscellaneous inverse hyperbolic tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.3.7 #69 -/
def rule25 : CRule where
  id := "integration.rubi_7_3_7_r69"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:69"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2"))))) (.pow (.app2 .mul (.int 4) (.var "v2")) (.int (-1)))) (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.app1 .sech (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.int 1))))))]
  substs := [("I1", (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b", "v0", "v1", "v2", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .gt (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "v1") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2))))) (.int 0)]
  priority := 207649
  description := "RUBI 7.3.7 #69"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:69" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#69"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := []

/-- RUBI 7.3.7 #70 -/
def rule26 : CRule where
  id := "integration.rubi_7_3_7_r70"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:70"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))])) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2"))))) (.pow (.app2 .mul (.int 4) (.var "v2")) (.int (-1)))) (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.app2 .mul (.int (-1)) (.pow (.app1 .csch (.var "x")) (.int 2))) (.app2 .add (.var "n") (.int 1)))))]
  substs := [("I1", (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "v0", "v1", "v2", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .gt (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "v1") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2))))) (.int 0)]
  priority := 207650
  description := "RUBI 7.3.7 #70"
  provenance := migratedList "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:70" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#70"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S7_3_7
