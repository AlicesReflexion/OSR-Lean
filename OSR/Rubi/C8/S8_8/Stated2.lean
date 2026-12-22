module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.PolyLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.8 Polylogarithm function: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.8 #25 -/
def rule27 : CRule where
  id := "integration.rubi_8_8_r25"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.fn "v" (.args [(.var "x")]))])))
  result := (.app2 .mul (.var "q") (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))])))
  independent := ["q", "n"]
  conditions := [.ne (.var "q") (.int 0)]
  priority := 208040
  description := "RUBI 8.8 #25"
  provenance := migratedList "rubi:8 Special functions/8.8 Polylogarithm function:25" "8 Special functions/8.8 Polylogarithm function.m#25"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative]

/-- RUBI 8.8 #26 -/
def rule28 : CRule where
  id := "integration.rubi_8_8_r26"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "v" (.args [(.var "x")])) (.int (-1)))) (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.fn "v" (.args [(.var "x")]))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "q") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))]))) (.app2 .mul (.int (-1)) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))]))) (.pow (.fn "w" (.args [(.var "x")])) (.int (-1)))))]
  independent := ["q", "n"]
  conditions := [.ne (.var "q") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args [])]
  priority := 208041
  description := "RUBI 8.8 #26"
  provenance := migratedList "rubi:8 Special functions/8.8 Polylogarithm function:26" "8 Special functions/8.8 Polylogarithm function.m#26"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.differentiable]

end

end OSR.Rubi.S8_8
