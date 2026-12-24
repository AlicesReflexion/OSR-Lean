module

public import OSR.HeadSemantics
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.1.6 Miscellaneous inverse sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S5_1_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 5.1.6 #9 -/
def rule9 : CRule where
  id := "integration.rubi_5_1_6_r9"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206080
  description := "RUBI 5.1.6 #9"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:9" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #9 for `c b > 0`. -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r9_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .mul (.var "c") (.var "b")) (.int 0)]
  excluded := [(.var "x")]
  priority := 206080
  description := "RUBI 5.1.6 #9"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:9" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#9"

/-- The heads `rule9_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule9_nondegenerate.heads : List OSR.HeadSem := rule9.heads

/-- RUBI 5.1.6 #10 -/
def rule10 : CRule where
  id := "integration.rubi_5_1_6_r10"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206081
  description := "RUBI 5.1.6 #10"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:10" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #10 where the square root of `b` has a value and is not 0. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r10_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 206081
  description := "RUBI 5.1.6 #10"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:10" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#10"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

/-- RUBI 5.1.6 #11 -/
def rule11 : CRule where
  id := "integration.rubi_5_1_6_r11"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:11"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206082
  description := "RUBI 5.1.6 #11"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:11" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #11 where the square root of `b` has a value and is not 0. -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r11_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:11"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 206082
  description := "RUBI 5.1.6 #11"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:11" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#11"

/-- The heads `rule11_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule11_nondegenerate.heads : List OSR.HeadSem := rule11.heads

/-- RUBI 5.1.6 #17 -/
def rule17 : CRule where
  id := "integration.rubi_5_1_6_r17"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206088
  description := "RUBI 5.1.6 #17"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:17" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #17 for `c b > 0`. -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r17_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .root (.const .pi) (.int 2))) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.var "c")) (.int 2)) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .mul (.var "c") (.var "b")) (.int 0)]
  excluded := [(.var "x")]
  priority := 206088
  description := "RUBI 5.1.6 #17"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:17" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#17"

/-- The heads `rule17_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule17_nondegenerate.heads : List OSR.HeadSem := rule17.heads

/-- RUBI 5.1.6 #18 -/
def rule18 : CRule where
  id := "integration.rubi_5_1_6_r18"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206089
  description := "RUBI 5.1.6 #18"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:18" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #18 where the square root of `b` has a value and is not 0. -/
def rule18_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r18_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 206089
  description := "RUBI 5.1.6 #18"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:18" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#18"

/-- The heads `rule18_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule18_nondegenerate.heads : List OSR.HeadSem := rule18.heads

/-- RUBI 5.1.6 #19 -/
def rule19 : CRule where
  id := "integration.rubi_5_1_6_r19"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206090
  description := "RUBI 5.1.6 #19"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:19" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #19 where the square root of `b` has a value and is not 0. -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r19_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.var "b") (.int (-1)))) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 206090
  description := "RUBI 5.1.6 #19"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:19" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#19"

/-- The heads `rule19_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule19_nondegenerate.heads : List OSR.HeadSem := rule19.heads

/-- RUBI 5.1.6 #20 -/
def rule20 : CRule where
  id := "integration.rubi_5_1_6_r20"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206091
  description := "RUBI 5.1.6 #20"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:20" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #20 for `c b > 0`. -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r20_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.var "c") (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cos (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .mul (.var "c") (.var "b")) (.int 0)]
  excluded := [(.var "x")]
  priority := 206091
  description := "RUBI 5.1.6 #20"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:20" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#20"

/-- The heads `rule20_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule20_nondegenerate.heads : List OSR.HeadSem := rule20.heads

/-- RUBI 5.1.6 #21 -/
def rule21 : CRule where
  id := "integration.rubi_5_1_6_r21"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206092
  description := "RUBI 5.1.6 #21"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:21" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #21 where the square root of `b` has a value and is not 0. -/
def rule21_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r21_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 206092
  description := "RUBI 5.1.6 #21"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:21" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#21"

/-- The heads `rule21_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule21_nondegenerate.heads : List OSR.HeadSem := rule21.heads

/-- RUBI 5.1.6 #22 -/
def rule22 : CRule where
  id := "integration.rubi_5_1_6_r22"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 206093
  description := "RUBI 5.1.6 #22"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:22" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#22"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 5.1.6 #22 where the square root of `b` has a value and is not 0. -/
def rule22_nondegenerate : CRule where
  id := "integration.rubi_5_1_6_r22_nondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .cos (.app2 .mul (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.int 1) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 206093
  description := "RUBI 5.1.6 #22"
  provenance := migrated "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:22" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#22"

/-- The heads `rule22_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule22_nondegenerate.heads : List OSR.HeadSem := rule22.heads

end

end OSR.Rubi.S5_1_6
