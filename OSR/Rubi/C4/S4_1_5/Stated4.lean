module

public import OSR.HeadSemantics
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.5 trig^m (a cos+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_5

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.5 #13 -/
def rule13 : CRule where
  id := "integration.rubi_4_1_5_r13"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.int 1), (.var "n"), (.app2 .add (.var "n") (.int 1)), (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))])))
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204286
  description := "RUBI 4.1.5 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:13" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

/-- RUBI 4.1.5 #14 -/
def rule14 : CRule where
  id := "integration.rubi_4_1_5_r14"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.int 1), (.var "n"), (.app2 .add (.var "n") (.int 1)), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))])))
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204287
  description := "RUBI 4.1.5 #14"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:14" "4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

end

end OSR.Rubi.S4_1_5
