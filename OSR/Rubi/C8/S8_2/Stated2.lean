module

public import OSR.HeadSemantics
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Heads.HypergeometricPFQ
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.2 Fresnel integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.2 #29 -/
def rule29 : CRule where
  id := "integration.rubi_8_2_r29"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:29"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 8) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "x") (.int 2))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.int 1), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "b") (.int 2))) (.const .pi)) (.pow (.var "x") (.int 2)))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 8) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "x") (.int 2))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.int 1), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.var "b") (.int 2))) (.const .pi)) (.pow (.var "x") (.int 2)))]))))
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207876
  description := "RUBI 8.2 #29"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:29" "8 Special functions/8.2 Fresnel integral functions.m#29"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.fresnelS, OSR.Heads.fresnelC, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.2 #30 -/
def rule30 : CRule where
  id := "integration.rubi_8_2_r30"; legacyId := some "rubi:8 Special functions/8.2 Fresnel integral functions:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sin (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.const .pi)) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))]))) (.pow (.app2 .mul (.int 4) (.var "d")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 8) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "x") (.int 2))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.int 1), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d")) (.pow (.var "x") (.int 2)))])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 8) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "x") (.int 2))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.int 1), (.int 1), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.int 2), (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d")) (.pow (.var "x") (.int 2)))]))))
  independent := ["d", "b"]
  conditions := [.eq (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.pow (.const .pi) (.int 2)) (.pow (.int 4) (.int (-1)))) (.pow (.var "b") (.int 4))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 207877
  description := "RUBI 8.2 #30"
  provenance := migrated "rubi:8 Special functions/8.2 Fresnel integral functions:30" "8 Special functions/8.2 Fresnel integral functions.m#30"

/-- The heads `rule30` uses, with their registered meanings. -/
noncomputable def rule30.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.fresnelS, OSR.Heads.fresnelC, OSR.Heads.hypergeometricPFQ]

end

end OSR.Rubi.S8_2
