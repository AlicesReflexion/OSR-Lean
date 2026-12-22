module

public import OSR.HeadSemantics
public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.1.6 Miscellaneous inverse hyperbolic sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_1_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.1.6 #7 -/
def rule7 : CRule where
  id := "integration.rubi_7_1_6_r7"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "c") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207093
  description := "RUBI 7.1.6 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:7" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

/-- RUBI 7.1.6 #10 -/
def rule10 : CRule where
  id := "integration.rubi_7_1_6_r10"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app2 .mul (.var "c") (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207096
  description := "RUBI 7.1.6 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:10" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral, OSR.Heads.coshIntegral]

end

end OSR.Rubi.S7_1_6
