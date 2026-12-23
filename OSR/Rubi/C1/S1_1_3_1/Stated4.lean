module

public import OSR.HeadSemantics
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.1 (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.1 #42 -/
def rule43 : CRule where
  id := "integration.rubi_1_1_3_1_r42"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:42"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))), (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.int 1)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.var "n"))) (.pow (.var "a") (.int (-1))))])))
  independent := ["a", "b", "n", "p"]
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.nint (.var "p")) (.ge (.var "p") (.int 0)),
    .ne (.var "a") (.int 0),
    .or (.nint (.pow (.var "n") (.int (-1)))) (.gt (.pow (.var "n") (.int (-1))) (.int 0)),
    .ne (.var "n") (.int 0)]
  priority := 201002
  description := "RUBI 1.1.3.1 #42"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#42"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

end

end OSR.Rubi.S1_1_3_1
