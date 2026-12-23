module

public import OSR.HeadSemantics
public import OSR.Heads.Hypergeometric2F1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.3 (a+b x^2)^p (c+d x^2)^q: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.3 #31 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_2_3_r31"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.pow (.app2 .mul (.pow (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))])))
  independent := ["a", "b", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))]
  priority := 200474
  description := "RUBI 1.1.2.3 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#31"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

/-- RUBI 1.1.2.3 #31 for `(b c - a d)/a > 0`. -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_3_r31_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "p")) (.var "x")) (.pow (.app2 .mul (.pow (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))])))
  independent := ["a", "b", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 200474
  description := "RUBI 1.1.2.3 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:31" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#31"

/-- The heads `rule14_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule14_nondegenerate.heads : List OSR.HeadSem := rule14.heads

/-- RUBI 1.1.2.3 #32 -/
def rule15 : CRule where
  id := "integration.rubi_1_1_2_3_r32"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "p")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))])))
  independent := ["a", "b", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 200475
  description := "RUBI 1.1.2.3 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:32" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#32"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.hypergeometric2F1]

/-- RUBI 1.1.2.3 #32 for `c/a > 0`. -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_1_1_2_3_r32_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "p")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "p")), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1))))])))
  independent := ["a", "b", "p", "c", "d", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .nint (.var "p"),
    .nint (.var "q"),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 200475
  description := "RUBI 1.1.2.3 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:32" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#32"

/-- The heads `rule15_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule15_nondegenerate.heads : List OSR.HeadSem := rule15.heads

end

end OSR.Rubi.S1_1_2_3
