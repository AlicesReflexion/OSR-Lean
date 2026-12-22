module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.Heads.SinIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.6 Miscellaneous inverse sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_1_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.6 #14 -/
def rule14 : CRule where
  id := "integration.rubi_5_1_6_r14"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206085
  description := "RUBI 5.1.6 #14"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral, OSR.Heads.cosIntegral]

/-- RUBI 5.1.6 #14 for `c a/b ≥ π/2`. -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r14_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "c") (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))) (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))]
  excluded := [(.var "x")]
  priority := 206085
  description := "RUBI 5.1.6 #14"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:14" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#14"

/-- The heads `rule14_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule14_nondegenerate.heads : List OSR.HeadSem := rule14.heads

/-- RUBI 5.1.6 #15 -/
def rule15 : CRule where
  id := "integration.rubi_5_1_6_r15"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206086
  description := "RUBI 5.1.6 #15"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:15" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral, OSR.Heads.cosIntegral]

/-- RUBI 5.1.6 #15 for `a/b ≥ 0`. -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r15_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  excluded := [(.var "x")]
  priority := 206086
  description := "RUBI 5.1.6 #15"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:15" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#15"

/-- The heads `rule15_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule15_nondegenerate.heads : List OSR.HeadSem := rule15.heads

/-- RUBI 5.1.6 #16 -/
def rule16 : CRule where
  id := "integration.rubi_5_1_6_r16"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206087
  description := "RUBI 5.1.6 #16"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:16" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral, OSR.Heads.cosIntegral]

/-- RUBI 5.1.6 #16 for `a/b ≥ 0`. -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r16_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  excluded := [(.var "x")]
  priority := 206087
  description := "RUBI 5.1.6 #16"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:16" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#16"

/-- The heads `rule16_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule16_nondegenerate.heads : List OSR.HeadSem := rule16.heads

/-- RUBI 5.1.6 #23 -/
def rule23 : CRule where
  id := "integration.rubi_5_1_6_r23"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:23"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206094
  description := "RUBI 5.1.6 #23"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:23" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral, OSR.Heads.cosIntegral]

/-- RUBI 5.1.6 #23 for `c a/b ≥ π/2`. -/
def rule23_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r23_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:23"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "c") (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))) (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))]
  excluded := [(.var "x")]
  priority := 206094
  description := "RUBI 5.1.6 #23"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:23" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#23"

/-- The heads `rule23_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule23_nondegenerate.heads : List OSR.HeadSem := rule23.heads

/-- RUBI 5.1.6 #24 -/
def rule24 : CRule where
  id := "integration.rubi_5_1_6_r24"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206095
  description := "RUBI 5.1.6 #24"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:24" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral, OSR.Heads.cosIntegral]

/-- RUBI 5.1.6 #24 for `a/b ≥ 0`. -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r24_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  excluded := [(.var "x")]
  priority := 206095
  description := "RUBI 5.1.6 #24"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:24" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#24"

/-- The heads `rule24_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule24_nondegenerate.heads : List OSR.HeadSem := rule24.heads

/-- RUBI 5.1.6 #25 -/
def rule25 : CRule where
  id := "integration.rubi_5_1_6_r25"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206096
  description := "RUBI 5.1.6 #25"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:25" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.sinIntegral, OSR.Heads.cosIntegral]

/-- RUBI 5.1.6 #25 for `a/b ≥ 0`. -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r25_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ge (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0)]
  excluded := [(.var "x")]
  priority := 206096
  description := "RUBI 5.1.6 #25"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:25" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#25"

/-- The heads `rule25_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule25_nondegenerate.heads : List OSR.HeadSem := rule25.heads

end

end OSR.Rubi.S5_1_6
