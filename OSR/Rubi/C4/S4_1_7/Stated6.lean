module

public import OSR.Rubi.C4.S4_1_7.Stated4

@[expose] public section

/-! # Rubi section 4.1.7: variants of the elliptic rules (core v2 layout, docs/core-v2.md)

The conditions added here keep the elliptic parameter at most `1` (below `1` for `EllipticF` and
`EllipticPi`), so that the results are real at every amplitude. -/

namespace OSR.Rubi.S4_1_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #8 with the condition a + b ≥ 0, under which the result is real at every amplitude -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_4_1_7_r8_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:8"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.pow (.var "f") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1))))])))
  independent := ["a", "b", "e", "f"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ge (.app2 .add (.var "a") (.var "b")) (.int 0)]
  priority := 204382
  description := "RUBI 4.1.7 #8"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:8" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#8"

/-- The heads `rule9_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule9_nondegenerate.heads : List OSR.HeadSem := rule9.heads

/-- RUBI 4.1.7 #12 with the condition a + b > 0, under which the result is real at every amplitude -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_4_1_7_r12_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.var "f")) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1))))])))
  independent := ["a", "b", "e", "f"]
  conditions := [.gt (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0)]
  priority := 204387
  description := "RUBI 4.1.7 #12"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:12" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#12"

/-- The heads `rule14_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule14_nondegenerate.heads : List OSR.HeadSem := rule14.heads

end

end OSR.Rubi.S4_1_7
