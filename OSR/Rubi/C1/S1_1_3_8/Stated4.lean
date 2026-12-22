module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.8 P(x) (c x)^m (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_8

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.8 #32 -/
def rule12 : CRule where
  id := "integration.rubi_1_1_3_8_r32"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "m"), (.var "n")])) (.int 1))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])))]) (.args [(.var "x")])))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ge (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.var "n"),
    .int (.fn "k" (.args [(.var "m"), (.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 201394
  description := "RUBI 1.1.3.8 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#32"

/-- The heads `rule12` uses, with their registered meanings. -/
noncomputable def rule12.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.derivative]

/-- RUBI 1.1.3.8 #33 -/
def rule13 : CRule where
  id := "integration.rubi_1_1_3_8_r33"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.fn "S" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1)))) (.pow (.var "x") (.var "m"))) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.fn "S" (.args [(.var "x")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int (-1))) (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "m")))) (.bind ⟨"arith1", "sum"⟩ "i" (.args [(.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.var "i")) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [(.var "i")]))) (.pow (.var "x") (.var "i")))]) (.args [(.int 0), (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))))))]
  independent := ["m", "a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args []),
    .gt (.var "n") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "S" (.args [(.var "x")]))]) (.args [])),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201395
  description := "RUBI 1.1.3.8 #33"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#33"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

/-- RUBI 1.1.3.8 #15 -/
def rule29 : CRule where
  id := "integration.rubi_1_1_3_8_r15"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "v1") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.pow (.var "x") (.var "n"))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))]
  independent := ["u0", "u1", "m", "v0", "v1", "n", "a", "b", "p"]
  conditions := [.eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201410
  description := "RUBI 1.1.3.8 #15"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p.m#15"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S1_1_3_8
