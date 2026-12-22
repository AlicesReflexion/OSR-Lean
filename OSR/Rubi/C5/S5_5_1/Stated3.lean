module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.5.1 u (a+b arcsec(c x))^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_5_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 5.5.1 #25 -/
def rule25 : CRule where
  id := "integration.release4173_5_5_1_r25"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:25"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.nint (.var "p"))) (.ge (.var "p") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206550
  description := "Rubi 4.17.3.0 5.5.1 #25"
  provenance := release "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := []

/-- Rubi 4.17.3.0 5.5.1 #26 -/
def rule26 : CRule where
  id := "integration.release4173_5_5_1_r26"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.nint (.var "p"))) (.ge (.var "p") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206551
  description := "Rubi 4.17.3.0 5.5.1 #26"
  provenance := release "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#26"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := []

/-- RUBI 5.5.1 #33 -/
def listRule33 : CRule where
  id := "integration.rubi_5_5_1_r33"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:33"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.nint (.var "p"))) (.ge (.var "p") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206564
  description := "RUBI 5.5.1 #33"
  provenance := migratedList "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:33" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#33"

/-- The heads `listRule33` uses, with their registered meanings. -/
noncomputable def listRule33.heads : List OSR.HeadSem := []

/-- RUBI 5.5.1 #34 -/
def listRule34 : CRule where
  id := "integration.rubi_5_5_1_r34"; legacyId := some "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:34"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")) (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.app2 .mul (.int (-1)) (.int 1))) (.int 2))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "p", "a", "b", "c"]
  conditions := [.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.int (.var "p")) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.gt (.var "p") (.int 0)) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))) (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.or (.gt (.var "p") (.int 0)) (.nint (.var "p"))) (.ge (.var "p") (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0)),
    .or (.or (.or (.or (.nint (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.ge (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0))) (.ge (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.nint (.var "p"))) (.ge (.var "p") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206565
  description := "RUBI 5.5.1 #34"
  provenance := migratedList "rubi:5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n:34" "5 Inverse trig functions/5.5 Inverse secant/5.5.1 u (a+b arcsec(c x))^n.m#34"

/-- The heads `listRule34` uses, with their registered meanings. -/
noncomputable def listRule34.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S5_5_1
