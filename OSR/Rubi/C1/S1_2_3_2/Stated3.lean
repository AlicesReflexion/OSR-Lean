module

public import OSR.HeadSemantics
public import OSR.Heads.GCD
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_3_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.2 #31 -/
def rule10 : CRule where
  id := "integration.rubi_1_2_3_2_r31"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")]))))]
  independent := ["m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .ne (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int 1),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202703
  description := "RUBI 1.2.3.2 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#31"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.greatestCommonDivisor]

end

end OSR.Rubi.S1_2_3_2
