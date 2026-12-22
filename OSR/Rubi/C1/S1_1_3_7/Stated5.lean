module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.EllipticE
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.7 P(x) (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.7 #51 -/
def rule10 : CRule where
  id := "integration.rubi_1_1_3_7_r51"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.app2 .mul (.pow (.var "b") (.app2 .add (.fn "k" (.args [(.var "n")])) (.int 1))) (.fn "Pq" (.args [(.var "x")]))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])))]) (.args [(.var "x")])))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ge (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.var "n"),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 201339
  description := "RUBI 1.1.3.7 #51"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:51" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#51"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.derivative]

/-- RUBI 1.1.3.7 #42 -/
def rule33 : CRule where
  id := "integration.rubi_1_1_3_7_r42"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:42"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 4)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 3))) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 3) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.var "d")) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.var "x")) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.pow (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.fn "s" (.args [(.var "b"), (.var "a")]))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.var "x") (.int 4)))) (.pow (.pow (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2))) (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2))))) (.pow (.pow (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 6)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app1 .arccos (.app2 .mul (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.fn "s" (.args [(.var "b"), (.var "a")])) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.fn "s" (.args [(.var "b"), (.var "a")])) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "x") (.int 2)))) (.int (-1))))), (.app2 .mul (.app2 .add (.int 2) (.app2 .root (.int 3) (.int 2))) (.pow (.int 4) (.int (-1))))]))))
  independent := ["c", "d", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))))) (.var "d"))) (.int 0),
    .ne (.fn "s" (.args [(.var "b"), (.var "a")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201362
  description := "RUBI 1.1.3.7 #42"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:42" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#42"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 1.1.3.7 #48 -/
def rule53 : CRule where
  id := "integration.rubi_1_1_3_7_r48"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.fn "Px" (.args [(.var "x")])) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.fn "Px" (.args [(.app2 .add (.app2 .mul (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "d") (.int (-1)))))])) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.var "n"))))) (.var "p"))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))))]
  independent := ["q", "a", "b", "c", "d", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "q"),
    .rat (.var "n"),
    .nint (.var "n"),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201382
  description := "RUBI 1.1.3.7 #48"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:48" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#48"

/-- The heads `rule53` uses, with their registered meanings. -/
noncomputable def rule53.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.denominator]

end

end OSR.Rubi.S1_1_3_7
