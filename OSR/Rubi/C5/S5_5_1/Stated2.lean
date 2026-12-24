module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.5.1 u (a+b arcsec(c x))^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_5_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.5.1 #11 -/
def rule11 : CRule where
  id := "integration.rubi_5_5_1_r11"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))), (.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))]
  priority := 206536
  description := "RUBI 5.5.1 #11"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:11" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.5.1 #12 -/
def rule12 : CRule where
  id := "integration.rubi_5_5_1_r12"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))]
  priority := 206537
  description := "RUBI 5.5.1 #12"
  provenance := migrated "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:12" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- Rubi 4.17.3.0 5.5.1 #15 -/
def rule15 : CRule where
  id := "integration.release4173_5_5_1_r15"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:15"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206540
  description := "Rubi 4.17.3.0 5.5.1 #15"
  provenance := release "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 5.5.1 #16 -/
def rule16 : CRule where
  id := "integration.release4173_5_5_1_r16"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:16"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206541
  description := "Rubi 4.17.3.0 5.5.1 #16"
  provenance := release "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 5.5.1 #33 -/
def rule33 : CRule where
  id := "integration.release4173_5_5_1_r33"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:33"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206558
  description := "Rubi 4.17.3.0 5.5.1 #33"
  provenance := release "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 5.5.1 #34 -/
def rule34 : CRule where
  id := "integration.release4173_5_5_1_r34"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:34"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206559
  description := "Rubi 4.17.3.0 5.5.1 #34"
  provenance := release "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := []

/-- RUBI 5.5.1 #31 -/
def listRule31 : CRule where
  id := "integration.rubi_5_5_1_r31"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:31"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206562
  description := "RUBI 5.5.1 #31"
  provenance := migratedList "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:31" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#31"

/-- The heads `listRule31` uses, with their registered meanings. -/
noncomputable def listRule31.heads : List OSR.HeadSem := []

/-- RUBI 5.5.1 #32 -/
def listRule32 : CRule where
  id := "integration.rubi_5_5_1_r32"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:32"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "p", "a", "b", "c"]
  offCutComplex := [(.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))]
  priority := 206563
  description := "RUBI 5.5.1 #32"
  provenance := migratedList "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:32" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#32"

/-- The heads `listRule32` uses, with their registered meanings. -/
noncomputable def listRule32.heads : List OSR.HeadSem := []

/-- RUBI 5.5.1 #35 -/
def listRule35 : CRule where
  id := "integration.rubi_5_5_1_r35"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:35"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206566
  description := "RUBI 5.5.1 #35"
  provenance := migratedList "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:35" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#35"

/-- The heads `listRule35` uses, with their registered meanings. -/
noncomputable def listRule35.heads : List OSR.HeadSem := []

/-- RUBI 5.5.1 #36 -/
def listRule36 : CRule where
  id := "integration.rubi_5_5_1_r36"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:36"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.fn "u" (.args [(.var "x")]))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206567
  description := "RUBI 5.5.1 #36"
  provenance := migratedList "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:36" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#36"

/-- The heads `listRule36` uses, with their registered meanings. -/
noncomputable def listRule36.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S5_5_1
