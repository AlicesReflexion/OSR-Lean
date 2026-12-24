module

public import OSR.HeadSemantics
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.12 (e x)^m (a+b sin(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_12

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #1 -/
def rule1 : CRule where
  id := "integration.rubi_4_1_12_r1"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204559
  description := "RUBI 4.1.12 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.fresnelS]

/-- RUBI 4.1.12 #1 where the square root of `d` has a value and is not 0. -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0)]
  priority := 204559
  description := "RUBI 4.1.12 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:1" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#1"

/-- The heads `rule1_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule1_nondegenerate.heads : List OSR.HeadSem := rule1.heads

/-- RUBI 4.1.12 #2 -/
def rule2 : CRule where
  id := "integration.rubi_4_1_12_r2"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204560
  description := "RUBI 4.1.12 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.fresnelC]

/-- RUBI 4.1.12 #2 where the square root of `d` has a value and is not 0. -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_12_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2"
  shape := .antideriv; x := "x"
  body := (.app1 .cos (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))
  independent := ["d", "e", "f"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .root (.var "d") (.int 2)) (.int 0)]
  priority := 204560
  description := "RUBI 4.1.12 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:2" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#2"

/-- The heads `rule2_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule2_nondegenerate.heads : List OSR.HeadSem := rule2.heads

end

end OSR.Rubi.S4_1_12
