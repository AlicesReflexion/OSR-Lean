module

public import OSR.HeadSemantics
public import OSR.Heads.BesselJ
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.10 Bessel functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_10

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.10 #1 -/
def listRule1 : CRule where
  id := "integration.rubi_8_10_r1"; legacyId := some "rubi:8 Special functions/8.10 Bessel functions:1"
  shape := .antideriv; x := "x"
  body := (.head ⟨"rubi1", "BesselJ"⟩ (.args [(.int 1), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "BesselJ"⟩ (.args [(.int 0), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1))))
  independent := ["a", "b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 208086
  description := "RUBI 8.10 #1"
  provenance := migrated "rubi:8 Special functions/8.10 Bessel functions:1" "8 Special functions/8.10 Bessel functions.m#1"

/-- The heads `listRule1` uses, with their registered meanings. -/
noncomputable def listRule1.heads : List OSR.HeadSem := [OSR.Heads.besselJ]

/-- RUBI 8.10 #2 -/
def listRule2 : CRule where
  id := "integration.rubi_8_10_r2"; legacyId := some "rubi:8 Special functions/8.10 Bessel functions:2"
  shape := .antiderivRec; x := "x"
  body := (.head ⟨"rubi1", "BesselJ"⟩ (.args [(.var "n"), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"rubi1", "BesselJ"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.head ⟨"rubi1", "BesselJ"⟩ (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))])))]
  independent := ["n", "a", "b"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 208087
  description := "RUBI 8.10 #2"
  provenance := migrated "rubi:8 Special functions/8.10 Bessel functions:2" "8 Special functions/8.10 Bessel functions.m#2"

/-- The heads `listRule2` uses, with their registered meanings. -/
noncomputable def listRule2.heads : List OSR.HeadSem := [OSR.Heads.besselJ]

end

end OSR.Rubi.S8_10
