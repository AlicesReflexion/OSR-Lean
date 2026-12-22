module

public import OSR.HeadSemantics
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.7 (c+d x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_2_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.7 #48 -/
def rule39 : CRule where
  id := "integration.rubi_1_1_2_7_r48"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:48"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))) (.int (-1))))])))
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 200673
  description := "RUBI 1.1.2.7 #48"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:48" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#48"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

/-- RUBI 1.1.2.7 #48 for `a b < 0 < b c^2 + a d^2`. -/
def rule39_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_7_r48_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:48"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "d") (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)))) (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))) (.var "p"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .add (.var "n") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))) (.int (-1))))])))
  independent := ["c", "d", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.int 0) (.app2 .mul (.var "a") (.var "b")),
    .gt (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 200673
  description := "RUBI 1.1.2.7 #48"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p:48" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m#48"

/-- The heads `rule39_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule39_nondegenerate.heads : List OSR.HeadSem := rule39.heads

end

end OSR.Rubi.S1_1_2_7
