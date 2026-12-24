module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.1 (a+b arctan(c x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.3.1 #3 -/
def rule3 : CRule where
  id := "integration.rubi_5_3_1_r3"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.pow (.var "x") (.var "n")))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.pow (.var "x") (.var "n")))))) (.pow (.int 2) (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "c") (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  priority := 206119
  description := "RUBI 5.3.1 #3"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:3" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.1 #4 -/
def rule4 : CRule where
  id := "integration.rubi_5_3_1_r4"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "c") (.int (-1))))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "c") (.int (-1))))))) (.pow (.int 2) (.int (-1))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "c") (.int (-2)))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))]
  priority := 206120
  description := "RUBI 5.3.1 #4"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:4" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.1 #9 -/
def rule7 : CRule where
  id := "integration.rubi_5_3_1_r9"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206123
  description := "RUBI 5.3.1 #9"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:9" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#9"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 5.3.1 #10 -/
def rule8 : CRule where
  id := "integration.rubi_5_3_1_r10"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n")))) (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206124
  description := "RUBI 5.3.1 #10"
  provenance := migratedList "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#10"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end

end OSR.Rubi.S5_3_1
