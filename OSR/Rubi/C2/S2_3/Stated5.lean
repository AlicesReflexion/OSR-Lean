module

public import OSR.HeadSemantics
public import OSR.Heads.ExpIntegralEi
public import OSR.Heads.IncompleteGamma
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #12 -/
def rule14 : CRule where
  id := "integration.rubi_2_3_r12"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:12"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.var "a"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))]
  priority := 203324
  description := "RUBI 2.3 #12"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:12" "2 Exponentials/2.3 Miscellaneous exponentials.m#12"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 2.3 #12 for `b ln(F) < 0` and `n` that is not an odd integer. -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_2_3_r12_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:12"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.var "a"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))]))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F"))) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.nint (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F"))),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 203324
  description := "RUBI 2.3 #12"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:12" "2 Exponentials/2.3 Miscellaneous exponentials.m#12"

/-- The heads `rule14_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule14_nondegenerate.heads : List OSR.HeadSem := rule14.heads

/-- RUBI 2.3 #14 -/
def rule16 : CRule where
  id := "integration.rubi_2_3_r14"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))]))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "n", "e", "f"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))]
  priority := 203326
  description := "RUBI 2.3 #14"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:14" "2 Exponentials/2.3 Miscellaneous exponentials.m#14"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- RUBI 2.3 #21 -/
def rule25 : CRule where
  id := "integration.rubi_2_3_r21"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.var "a"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))])))
  independent := ["e", "f", "m", "F", "a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))]
  priority := 203335
  description := "RUBI 2.3 #21"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:21" "2 Exponentials/2.3 Miscellaneous exponentials.m#21"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 2.3 #21 for `b ln(F) < 0` and `n` that is not an odd integer. -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_2_3_r21_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.var "a"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))])))
  independent := ["e", "f", "m", "F", "a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F"))),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 203335
  description := "RUBI 2.3 #21"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:21" "2 Exponentials/2.3 Miscellaneous exponentials.m#21"

/-- The heads `rule25_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule25_nondegenerate.heads : List OSR.HeadSem := rule25.heads

/-- RUBI 2.3 #41 -/
def rule45 : CRule where
  id := "integration.rubi_2_3_r41"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:41"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))) (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))])))
  independent := ["F", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))]
  priority := 203355
  description := "RUBI 2.3 #41"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:41" "2 Exponentials/2.3 Miscellaneous exponentials.m#41"

/-- The heads `rule45` uses, with their registered meanings. -/
noncomputable def rule45.heads : List OSR.HeadSem := [OSR.Heads.expIntegralEi]

/-- Rubi 4.17.3.0 2.3 #99 -/
def rule99 : CRule where
  id := "integration.release4173_2_3_r99"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.int 1) (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))) (.app1 .ln (.var "F")))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))) (.app1 .ln (.var "F"))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1)))))) (.int (-1))))
  independent := ["F", "d", "c", "a", "b", "n", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))) (.app1 .ln (.var "F")))]
  priority := 203406
  description := "Rubi 4.17.3.0 2.3 #99"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#99"

/-- The heads `rule99` uses, with their registered meanings. -/
noncomputable def rule99.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- Rubi 4.17.3.0 2.3 #99 for `d ln(F) < 0` and `m` that is not an odd integer. -/
def rule99_nondegenerate : CRule where
  id := "integration.release4173_2_3_r99_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.int 1) (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))) (.app1 .ln (.var "F")))]))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.var "m"))) (.app1 .ln (.var "F"))) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1)))))) (.int (-1))))
  independent := ["F", "d", "c", "a", "b", "n", "m"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "d") (.app1 .ln (.var "F"))),
    .or (.nint (.var "m")) (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))]
  priority := 203406
  description := "Rubi 4.17.3.0 2.3 #99"
  provenance := release "2 Exponentials/2.3 Miscellaneous exponentials.m#99"

/-- The heads `rule99_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule99_nondegenerate.heads : List OSR.HeadSem := rule99.heads

end

end OSR.Rubi.S2_3
