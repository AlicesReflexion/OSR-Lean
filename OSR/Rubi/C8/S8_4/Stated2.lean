module

public import OSR.HeadSemantics
public import OSR.Heads.CosIntegral
public import OSR.Heads.EulerGamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.SinIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.4 Trig integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.4 #3 -/
def rule3 : CRule where
  id := "integration.rubi_8_4_r3"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))]))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 207931
  description := "RUBI 8.4 #3"
  provenance := migrated "rubi:8 Special functions/8.4 Trig integral functions:3" "8 Special functions/8.4 Trig integral functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.sinIntegral, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.4 #4 -/
def rule4 : CRule where
  id := "integration.rubi_8_4_r4"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))])))) (.app2 .mul (.head ⟨"nums1", "gamma"⟩ (.args [])) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207932
  description := "RUBI 8.4 #4"
  provenance := migrated "rubi:8 Special functions/8.4 Trig integral functions:4" "8 Special functions/8.4 Trig integral functions.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.cosIntegral, OSR.Heads.hypergeometricPFQ, OSR.Heads.eulerGamma]

/-- RUBI 8.4 #4 with `b > 0`. -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_8_4_r4_nondegenerate"; legacyId := some "rubi:8 Special functions/8.4 Trig integral functions:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.var "x"))])))) (.app2 .mul (.head ⟨"nums1", "gamma"⟩ (.args [])) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207932
  description := "RUBI 8.4 #4"
  provenance := migrated "rubi:8 Special functions/8.4 Trig integral functions:4" "8 Special functions/8.4 Trig integral functions.m#4"

/-- The heads `rule4_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule4_nondegenerate.heads : List OSR.HeadSem := rule4.heads

end

end OSR.Rubi.S8_4
