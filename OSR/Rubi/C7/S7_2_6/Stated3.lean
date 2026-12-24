module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.Heads.Erfi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.6 Miscellaneous inverse hyperbolic cosine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_2_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.2.6 #5 -/
def rule5 : CRule where
  id := "integration.rubi_7_2_6_r5"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207242
  description := "RUBI 7.2.6 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #5 where the square root of `b` has a value and is not 0. -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r5_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 207242
  description := "RUBI 7.2.6 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#5"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

/-- RUBI 7.2.6 #6 -/
def rule6 : CRule where
  id := "integration.rubi_7_2_6_r6"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207243
  description := "RUBI 7.2.6 #6"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #6 where the square root of `b` has a value and is not 0. -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r6_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207243
  description := "RUBI 7.2.6 #6"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:6" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#6"

/-- The heads `rule6_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule6_nondegenerate.heads : List OSR.HeadSem := rule6.heads

/-- RUBI 7.2.6 #10 -/
def rule10 : CRule where
  id := "integration.rubi_7_2_6_r10"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207247
  description := "RUBI 7.2.6 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #10 where the square root of `b` has a value and is not 0. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r10_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 207247
  description := "RUBI 7.2.6 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:10" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#10"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

/-- RUBI 7.2.6 #11 -/
def rule11 : CRule where
  id := "integration.rubi_7_2_6_r11"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207248
  description := "RUBI 7.2.6 #11"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #11 where the square root of `b` has a value and is not 0. -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r11_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "b") (.int 2)) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207248
  description := "RUBI 7.2.6 #11"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:11" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#11"

/-- The heads `rule11_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule11_nondegenerate.heads : List OSR.HeadSem := rule11.heads

/-- RUBI 7.2.6 #12 -/
def rule12 : CRule where
  id := "integration.rubi_7_2_6_r12"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.var "x")]
  priority := 207249
  description := "RUBI 7.2.6 #12"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #12 where the square root of `b` has a value and is not 0. -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r12_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .sinh (.app2 .mul (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  excluded := [(.var "x")]
  priority := 207249
  description := "RUBI 7.2.6 #12"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:12" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#12"

/-- The heads `rule12_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule12_nondegenerate.heads : List OSR.HeadSem := rule12.heads

/-- RUBI 7.2.6 #13 -/
def rule13 : CRule where
  id := "integration.rubi_7_2_6_r13"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207250
  description := "RUBI 7.2.6 #13"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.2.6 #13 where the square root of `b` has a value and is not 0. -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_7_2_6_r13_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.app1 .cosh (.app2 .mul (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.var "d")) (.var "x")) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207250
  description := "RUBI 7.2.6 #13"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:13" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#13"

/-- The heads `rule13_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule13_nondegenerate.heads : List OSR.HeadSem := rule13.heads

end

end OSR.Rubi.S7_2_6
