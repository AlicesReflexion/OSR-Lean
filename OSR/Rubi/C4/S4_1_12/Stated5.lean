module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.12 (e x)^m (a+b sin(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #23 -/
def rule25 : CRule where
  id := "integration.rubi_4_1_12_r23"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:23"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204583
  description := "RUBI 4.1.12 #23"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:23" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#23"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral]

/-- RUBI 4.1.12 #24 -/
def rule26 : CRule where
  id := "integration.rubi_4_1_12_r24"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 204584
  description := "RUBI 4.1.12 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#24"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.cosIntegral]

/-- RUBI 4.1.12 #24 for `d > 0` and `n` that is not an odd integer. -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r24_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "d") (.int 0),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 204584
  description := "RUBI 4.1.12 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#24"

/-- The heads `rule26_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule26_nondegenerate.heads : List OSR.HeadSem := rule26.heads

end

end OSR.Rubi.S4_1_12
