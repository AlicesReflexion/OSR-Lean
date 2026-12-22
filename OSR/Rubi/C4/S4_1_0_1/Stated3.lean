module

public import OSR.HeadSemantics
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.0.1 (a sin)^m (b trg)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_0_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1 #26 -/
def rule14 : CRule where
  id := "integration.rubi_4_1_0_1_r26"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "m")])) (.var "a")) (.var "b")) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "m")])) (.int (-1))))) (.pow (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .ne (.fn "k" (.args [(.var "m")])) (.int 0),
    .or (.nrat (.var "m")) (.eq (.fn "k" (.args [(.var "m")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203778
  description := "RUBI 4.1.0.1 #26"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:26" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#26"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 4.1.0.1 #27 -/
def rule15 : CRule where
  id := "integration.rubi_4_1_0_1_r27"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))) (.var "a")) (.var "b")) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.app2 .mul (.int 2) (.fn "k" (.args [(.var "m")])))))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "m")])) (.int (-1))))) (.pow (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .ne (.fn "k" (.args [(.var "m")])) (.int 0),
    .or (.nrat (.var "m")) (.eq (.fn "k" (.args [(.var "m")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203779
  description := "RUBI 4.1.0.1 #27"
  provenance := migratedList "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:27" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#27"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.denominator]

end

end OSR.Rubi.S4_1_0_1
