module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.Heads.Erfi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #9 -/
def rule10 : CRule where
  id := "integration.rubi_2_3_r9"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:9"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.ne (.app2 .root (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int 2)) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203320
  description := "RUBI 2.3 #9"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:9" "2 Exponentials/2.3 Miscellaneous exponentials.m#9"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.erfi]

/-- RUBI 2.3 #10 -/
def rule11 : CRule where
  id := "integration.rubi_2_3_r10"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.var "b"),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203321
  description := "RUBI 2.3 #10"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10" "2 Exponentials/2.3 Miscellaneous exponentials.m#10"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 2.3 #10 for `b ln(F) < 0`. -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_2_3_r10_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.gt (.int 0) (.var "b"),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F")))]
  priority := 203321
  description := "RUBI 2.3 #10"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10" "2 Exponentials/2.3 Miscellaneous exponentials.m#10"

/-- The heads `rule11_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule11_nondegenerate.heads : List OSR.HeadSem := rule11.heads

/-- RUBI 2.3 #66 -/
def rule81 : CRule where
  id := "integration.rubi_2_3_r66"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))))
  independent := ["F", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203389
  description := "RUBI 2.3 #66"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66" "2 Exponentials/2.3 Miscellaneous exponentials.m#66"

/-- The heads `rule81` uses, with their registered meanings. -/
noncomputable def rule81.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 2.3 #66 for `a ln(F) < 0` and `b ln(F) < 0`. -/
def rule81_nondegenerate : CRule where
  id := "integration.rubi_2_3_r66_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))))
  independent := ["F", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .gt (.int 0) (.app2 .mul (.var "a") (.app1 .ln (.var "F"))),
    .gt (.int 0) (.app2 .mul (.var "b") (.app1 .ln (.var "F")))]
  priority := 203389
  description := "RUBI 2.3 #66"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66" "2 Exponentials/2.3 Miscellaneous exponentials.m#66"

/-- The heads `rule81_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule81_nondegenerate.heads : List OSR.HeadSem := rule81.heads

end

end OSR.Rubi.S2_3
