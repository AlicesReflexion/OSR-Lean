module

public import OSR.HeadSemantics
public import OSR.Heads.CoshIntegral
public import OSR.Heads.SinhIntegral
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.1.12 (e x)^m (a+b sinh(c+d x^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S6_1_12

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.1.12 #17 -/
def rule19 : CRule where
  id := "integration.rubi_6_1_12_r17"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:17"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .sinh (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "SinhIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 206636
  description := "RUBI 6.1.12 #17"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:17" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#17"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.sinhIntegral]

/-- RUBI 6.1.12 #18 -/
def rule20 : CRule where
  id := "integration.rubi_6_1_12_r18"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 206637
  description := "RUBI 6.1.12 #18"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#18"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.coshIntegral]

/-- RUBI 6.1.12 #18 for `d > 0` and `n` that is not an odd integer. -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_6_1_12_r18_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cosh (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .gt (.var "d") (.int 0),
    .or (.nint (.var "n")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 206637
  description := "RUBI 6.1.12 #18"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:18" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p.m#18"

/-- The heads `rule20_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule20_nondegenerate.heads : List OSR.HeadSem := rule20.heads

end

end OSR.Rubi.S6_1_12
