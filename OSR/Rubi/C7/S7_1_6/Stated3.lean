module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.Heads.Erfi
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.1.6 Miscellaneous inverse hyperbolic sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S7_1_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.1.6 #5 -/
def rule5 : CRule where
  id := "integration.rubi_7_1_6_r5"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207091
  description := "RUBI 7.1.6 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 7.1.6 #5 for real `b`. -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_7_1_6_r5_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 207091
  description := "RUBI 7.1.6 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#5"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

/-- RUBI 7.1.6 #8 -/
def rule8 : CRule where
  id := "integration.rubi_7_1_6_r8"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.int 1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207094
  description := "RUBI 7.1.6 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.1.6 #8 where the square root of `b` has a value and is not 0. -/
def rule8_nondegenerate : CRule where
  id := "integration.rubi_7_1_6_r8_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.int 1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207094
  description := "RUBI 7.1.6 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#8"

/-- The heads `rule8_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule8_nondegenerate.heads : List OSR.HeadSem := rule8.heads

/-- RUBI 7.1.6 #9 -/
def rule9 : CRule where
  id := "integration.rubi_7_1_6_r9"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207095
  description := "RUBI 7.1.6 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 7.1.6 #9 for real `b`. -/
def rule9_nondegenerate : CRule where
  id := "integration.rubi_7_1_6_r9_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 207095
  description := "RUBI 7.1.6 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#9"

/-- The heads `rule9_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule9_nondegenerate.heads : List OSR.HeadSem := rule9.heads

end

end OSR.Rubi.S7_1_6
