module

public import OSR.HeadSemantics
public import OSR.Heads.EulerGamma
public import OSR.Heads.ExpIntegralE
public import OSR.Heads.Gamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 8.3 Exponential integral functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 8.3 #3 -/
def rule3 : CRule where
  id := "integration.rubi_8_3_r3"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207905
  description := "RUBI 8.3 #3"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:3" "8 Special functions/8.3 Exponential integral functions.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.expIntegralE, OSR.Heads.hypergeometricPFQ, OSR.Heads.eulerGamma]

/-- RUBI 8.3 #3 with `b > 0`. -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_8_3_r3_nondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.var "b") (.var "x"))])) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2))))
  independent := ["b"]
  conditions := [.ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207905
  description := "RUBI 8.3 #3"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:3" "8 Special functions/8.3 Exponential integral functions.m#3"

/-- The heads `rule3_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule3_nondegenerate.heads : List OSR.HeadSem := rule3.heads

/-- RUBI 8.3 #5 -/
def rule5 : CRule where
  id := "integration.rubi_8_3_r5"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1))]))) (.app1 .ln (.var "x"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.var "x")]
  priority := 207907
  description := "RUBI 8.3 #5"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:5" "8 Special functions/8.3 Exponential integral functions.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.gamma, OSR.Heads.expIntegralE, OSR.Heads.hypergeometricPFQ]

/-- RUBI 8.3 #5 with `b > 0`. -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_8_3_r5_nondegenerate"; legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:5"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.var "n"), (.app2 .mul (.var "b") (.var "x"))])))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1))]))) (.app1 .ln (.var "x"))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))))
  independent := ["d", "m", "n", "b"]
  conditions := [.eq (.app2 .add (.var "m") (.var "n")) (.int 0),
    .nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 207907
  description := "RUBI 8.3 #5"
  provenance := migrated "rubi:8 Special functions/8.3 Exponential integral functions:5" "8 Special functions/8.3 Exponential integral functions.m#5"

/-- The heads `rule5_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule5_nondegenerate.heads : List OSR.HeadSem := rule5.heads

end

end OSR.Rubi.S8_3
