module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.7 Miscellaneous inverse tangent: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.7 #74 -/
def rule27 : CRule where
  id := "integration.rubi_5_3_7_r74"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:74"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))])) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2"))))) (.pow (.app2 .mul (.int 4) (.var "v2")) (.int (-1)))) (.var "n")) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.app1 .sec (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.int 1))))))]
  substs := [("I1", (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["a", "b", "v0", "v1", "v2", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .gt (.int 0) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.pow (.var "v1") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2)))) (.int 0)]
  priority := 206469
  description := "RUBI 5.3.7 #74"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:74" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#74"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #75 -/
def rule28 : CRule where
  id := "integration.rubi_5_3_7_r75"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:75"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.fn "f" (.args [(.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))])) (.pow (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2"))))) (.pow (.app2 .mul (.int 4) (.var "v2")) (.int (-1)))) (.var "n"))) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.app1 .csc (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "n") (.int 1))))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "v0", "v1", "v2", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .gt (.int 0) (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.pow (.var "v1") (.int 2))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2)))) (.int 0)]
  priority := 206470
  description := "RUBI 5.3.7 #75"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:75" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#75"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := []

/-- RUBI 5.3.7 #71 -/
def rule75 : CRule where
  id := "integration.rubi_5_3_7_r71"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .arctan (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.app1 .ln (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))]
  independent := ["v0", "v1", "w0", "w1", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "v0") (.var "b")) (.app2 .mul (.var "v1") (.var "a")),
    .eq (.app2 .mul (.var "w0") (.var "b")) (.app2 .mul (.var "w1") (.var "a")),
    .ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206517
  description := "RUBI 5.3.7 #71"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:71" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#71"

/-- The heads `rule75` uses, with their registered meanings. -/
noncomputable def rule75.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

end

end OSR.Rubi.S5_3_7
