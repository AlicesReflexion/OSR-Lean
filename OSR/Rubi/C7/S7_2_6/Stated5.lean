module

public import OSR.HeadSemantics
public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.6 Miscellaneous inverse hyperbolic cosine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_2_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.2.6 #8 -/
def rule8 : CRule where
  id := "integration.rubi_7_2_6_r8"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207245
  description := "RUBI 7.2.6 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:8" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #9 -/
def rule9 : CRule where
  id := "integration.rubi_7_2_6_r9"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207246
  description := "RUBI 7.2.6 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:9" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #14 -/
def rule14 : CRule where
  id := "integration.rubi_7_2_6_r14"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int 2) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207251
  description := "RUBI 7.2.6 #14"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:14" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.2.6 #15 -/
def rule15 : CRule where
  id := "integration.rubi_7_2_6_r15"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.app2 .root (.app2 .add (.int (-2)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.pow (.var "b") (.int 2))) (.app2 .root (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.int 2))) (.int (-1)))))
  independent := ["a", "b", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207252
  description := "RUBI 7.2.6 #15"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine:15" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.6 Miscellaneous inverse hyperbolic cosine.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

end

end OSR.Rubi.S7_2_6
