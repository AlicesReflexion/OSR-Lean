module

public import OSR.HeadSemantics
public import OSR.Heads.GCD
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_3_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.3.6 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_2_3_6_r1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202967
  description := "RUBI 1.2.3.6 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.3.6 #6 -/
def rule5 : CRule where
  id := "integration.rubi_1_2_3_6_r6"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202971
  description := "RUBI 1.2.3.6 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:6" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#6"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.3.6 #7 -/
def rule6 : CRule where
  id := "integration.rubi_1_2_3_6_r7"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202972
  description := "RUBI 1.2.3.6 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#7"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.3.6 #21 -/
def rule10 : CRule where
  id := "integration.rubi_1_2_3_6_r21"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1)))))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")]))))]
  independent := ["m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .ne (.head ⟨"arith1", "gcd"⟩ (.args [(.app2 .add (.var "m") (.int 1)), (.var "n")])) (.int 1),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202976
  description := "RUBI 1.2.3.6 #21"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#21"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.greatestCommonDivisor]

/-- Rubi 4.17.3.0 1.2.3.6 #12 -/
def rule12 : CRule where
  id := "integration.release4173_1_2_3_6_r12"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.var "n"))])) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))))) (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .add (.fn "Px" (.args [(.pow (.var "x") (.var "n"))])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]))) (.pow (.var "x") (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 2)))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))) (.pow (.var "x") (.app2 .mul (.var "n") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))))) (.int 1))) (.int (-1)))))))]
  independent := ["n", "d", "m", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))))) (.int 1)) (.int 0),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))) (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.app2 .mul (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))) (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202977
  description := "Rubi 4.17.3.0 1.2.3.6 #12"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#12"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.3.6 #29 -/
def rule13 : CRule where
  id := "integration.rubi_1_2_3_6_r29"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.bind ⟨"arith1", "sum"⟩ "j" (.args [(.app2 .mul (.app2 .mul (.pow (.pow (.var "d") (.var "j")) (.int (-1))) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "j"))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "j") (.app2 .mul (.var "k") (.var "n")))])) (.pow (.var "x") (.app2 .mul (.var "k") (.var "n"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "j"))) (.pow (.var "n") (.int (-1)))) (.int 1))])))]) (.args [(.int 0), (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202978
  description := "RUBI 1.2.3.6 #29"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:29" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#29"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

/-- RUBI 1.2.3.6 #23 -/
def rule15 : CRule where
  id := "integration.rubi_1_2_3_6_r23"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:23"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.int (-1)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.fn "Pq" (.args [(.pow (.var "x") (.int (-1)))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-2)) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "m"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202980
  description := "RUBI 1.2.3.6 #23"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#23"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.3.6 #24 -/
def rule16 : CRule where
  id := "integration.rubi_1_2_3_6_r24"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))) (.fn "Pq" (.args [(.app2 .mul (.pow (.var "d") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.var "n"))))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "d") (.app2 .mul (.int (-2)) (.var "n")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int (-2)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int 1))) (.int 1))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .rat (.var "m"),
    .nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202981
  description := "RUBI 1.2.3.6 #24"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#24"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.denominator]

/-- RUBI 1.2.3.6 #25 -/
def rule17 : CRule where
  id := "integration.rubi_1_2_3_6_r25"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:25"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))) (.pow (.pow (.var "x") (.int (-1))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.fn "Pq" (.args [(.pow (.var "x") (.int (-1)))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-2)) (.var "n"))))) (.var "p"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .nrat (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202982
  description := "RUBI 1.2.3.6 #25"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#25"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.3.6 #26 -/
def rule18 : CRule where
  id := "integration.rubi_1_2_3_6_r26"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:26"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.fn "Pq" (.args [(.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202983
  description := "RUBI 1.2.3.6 #26"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#26"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.denominator]

/-- RUBI 1.2.3.6 #16 -/
def rule22 : CRule where
  id := "integration.rubi_1_2_3_6_r16"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:16"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))))])) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.int 1))))]
  independent := ["m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202987
  description := "RUBI 1.2.3.6 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#16"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.3.6 #17 -/
def rule23 : CRule where
  id := "integration.rubi_1_2_3_6_r17"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .nint (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202988
  description := "RUBI 1.2.3.6 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#17"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.3.6 #11 -/
def listRule11 : CRule where
  id := "integration.rubi_1_2_3_6_r11"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["d", "m", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202994
  description := "RUBI 1.2.3.6 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:11" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#11"

/-- The heads `listRule11` uses, with their registered meanings. -/
noncomputable def listRule11.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.3.6 #19 -/
def listRule19 : CRule where
  id := "integration.rubi_1_2_3_6_r19"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202996
  description := "RUBI 1.2.3.6 #19"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#19"

/-- The heads `listRule19` uses, with their registered meanings. -/
noncomputable def listRule19.heads : List OSR.HeadSem := []

/-- RUBI 1.2.3.6 #22 -/
def listRule22 : CRule where
  id := "integration.rubi_1_2_3_6_r22"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))])) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "d") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.app2 .add (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))]))) (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.int 1))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))))))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1)))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["d", "m", "n", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args []))) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 1))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))]) (.args [])) (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202997
  description := "RUBI 1.2.3.6 #22"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:22" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p.m#22"

/-- The heads `listRule22` uses, with their registered meanings. -/
noncomputable def listRule22.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

end

end OSR.Rubi.S1_2_3_6
