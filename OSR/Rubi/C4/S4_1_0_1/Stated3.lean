module

public import OSR.HeadSemantics
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.0.1 (a sin)^m (b trg)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_0_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1 #12 -/
def rule18 : CRule where
  id := "integration.rubi_4_1_0_1_r12"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 203780
  description := "RUBI 4.1.0.1 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#12"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

/-- RUBI 4.1.0.1 #12 for `m` that is not `-1, -3, …`. -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_4_1_0_1_r12_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .or (.nint (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1))))) (.gt (.var "m") (.int (-1)))]
  priority := 203780
  description := "RUBI 4.1.0.1 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:12" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#12"

/-- The heads `rule18_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule18_nondegenerate.heads : List OSR.HeadSem := rule18.heads

/-- RUBI 4.1.0.1 #13 -/
def rule19 : CRule where
  id := "integration.rubi_4_1_0_1_r13"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))]
  priority := 203781
  description := "RUBI 4.1.0.1 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#13"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

/-- RUBI 4.1.0.1 #13 for `m` that is not `-1, -3, …`. -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_4_1_0_1_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.app2 .mul (.int 2) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.int 1))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))))))) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.int 3) (.var "m")) (.pow (.int 2) (.int (-1)))), (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))])))
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .int (.fn "k" (.args [(.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])),
    .or (.nint (.app2 .mul (.app2 .add (.int 1) (.var "m")) (.pow (.int 2) (.int (-1))))) (.gt (.var "m") (.int (-1)))]
  priority := 203781
  description := "RUBI 4.1.0.1 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:13" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#13"

/-- The heads `rule19_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule19_nondegenerate.heads : List OSR.HeadSem := rule19.heads

end

end OSR.Rubi.S4_1_0_1
