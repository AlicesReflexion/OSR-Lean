module

public import OSR.HeadSemantics
public import OSR.Heads.Atan2
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.5 trig^m (a cos+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.5 #7 -/
def rule7 : CRule where
  id := "integration.rubi_4_1_5_r7"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "a"), (.var "b")]))))) (.var "n")))]
  independent := ["a", "c", "d", "b", "n"]
  conditions := [.gt (.int 1) (.var "n"),
    .gt (.var "n") (.int (-1)),
    .gt (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204280
  description := "RUBI 4.1.5 #7"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:7" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.atan2]

/-- RUBI 4.1.5 #8 -/
def rule8 : CRule where
  id := "integration.rubi_4_1_5_r8"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 2)) (.int (-1)))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Atan2"⟩ (.args [(.var "a"), (.var "b")]))))) (.var "n")))]
  independent := ["a", "c", "d", "b", "n"]
  conditions := [.gt (.int 1) (.var "n"),
    .gt (.var "n") (.int (-1)),
    .ge (.int 0) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204281
  description := "RUBI 4.1.5 #8"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:8" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.atan2]

end

end OSR.Rubi.S4_1_5
