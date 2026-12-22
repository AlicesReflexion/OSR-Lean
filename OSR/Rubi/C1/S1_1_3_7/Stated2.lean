module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.3.7 P(x) (a+b x^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.3.7 #1 -/
def rule2 : CRule where
  id := "integration.rubi_1_1_3_7_r1"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .or (.int (.var "p")) (.eq (.var "n") (.int 1)),
    .or (.gt (.var "p") (.int 0)) (.eq (.var "n") (.int 1))]
  priority := 201331
  description := "RUBI 1.1.3.7 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:1" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#1"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.1.3.7 #2 -/
def rule3 : CRule where
  id := "integration.rubi_1_1_3_7_r2"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.var "x")]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201332
  description := "RUBI 1.1.3.7 #2"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#2"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polynomialQuotient, OSR.Heads.coefficient]

/-- RUBI 1.1.3.7 #3 -/
def rule4 : CRule where
  id := "integration.rubi_1_1_3_7_r3"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.var "n"),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201333
  description := "RUBI 1.1.3.7 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#3"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polynomialQuotient, OSR.Heads.polynomialRemainder, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.identity]

/-- RUBI 1.1.3.7 #4 -/
def rule7 : CRule where
  id := "integration.rubi_1_1_3_7_r4"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.fn "Pq" (.args [(.var "x")]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.var "x") (.fn "Pq" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201336
  description := "RUBI 1.1.3.7 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#4"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.derivative]

/-- RUBI 1.1.3.7 #19 -/
def rule8 : CRule where
  id := "integration.rubi_1_1_3_7_r19"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:19"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "P4" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)]))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [])) (.int 4),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201337
  description := "RUBI 1.1.3.7 #19"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#19"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #20 -/
def rule9 : CRule where
  id := "integration.rubi_1_1_3_7_r20"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:20"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.fn "P6" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 6)]))) (.pow (.var "x") (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [])) (.int 6),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 6)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 5)])) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 6)])))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P6" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201338
  description := "RUBI 1.1.3.7 #20"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:20" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#20"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #23 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_3_7_r23"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2))) (.pow (.var "b") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.app2 .mul (.var "a") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201343
  description := "RUBI 1.1.3.7 #23"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:23" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#23"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #24 -/
def rule15 : CRule where
  id := "integration.rubi_1_1_3_7_r24"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.var "b") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "a") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201344
  description := "RUBI 1.1.3.7 #24"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#24"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #25 -/
def rule16 : CRule where
  id := "integration.rubi_1_1_3_7_r25"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201345
  description := "RUBI 1.1.3.7 #25"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:25" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#25"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #26 -/
def rule17 : CRule where
  id := "integration.rubi_1_1_3_7_r26"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.var "b") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201346
  description := "RUBI 1.1.3.7 #26"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#26"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #27 -/
def rule18 : CRule where
  id := "integration.rubi_1_1_3_7_r27"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "a") (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201347
  description := "RUBI 1.1.3.7 #27"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#27"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #28 -/
def rule19 : CRule where
  id := "integration.rubi_1_1_3_7_r28"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201348
  description := "RUBI 1.1.3.7 #28"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:28" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#28"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #29 -/
def rule20 : CRule where
  id := "integration.rubi_1_1_3_7_r29"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201349
  description := "RUBI 1.1.3.7 #29"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#29"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #30 -/
def rule21 : CRule where
  id := "integration.rubi_1_1_3_7_r30"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1)))))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201350
  description := "RUBI 1.1.3.7 #30"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#30"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #31 -/
def rule22 : CRule where
  id := "integration.rubi_1_1_3_7_r31"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201351
  description := "RUBI 1.1.3.7 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#31"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #32 -/
def rule23 : CRule where
  id := "integration.rubi_1_1_3_7_r32"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.var "I1") (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .or (.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 3)))) (.int 0)) (.nrat (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1))))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201352
  description := "RUBI 1.1.3.7 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:32" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#32"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #33 -/
def rule24 : CRule where
  id := "integration.rubi_1_1_3_7_r33"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201353
  description := "RUBI 1.1.3.7 #33"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:33" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#33"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #34 -/
def rule25 : CRule where
  id := "integration.rubi_1_1_3_7_r34"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.var "a") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201354
  description := "RUBI 1.1.3.7 #34"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:34" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#34"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #35 -/
def rule26 : CRule where
  id := "integration.rubi_1_1_3_7_r35"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x")) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .gt (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 3)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201355
  description := "RUBI 1.1.3.7 #35"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:35" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#35"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #36 -/
def rule27 : CRule where
  id := "integration.rubi_1_1_3_7_r36"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P2" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))))) (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))),
    .ne (.app2 .add (.app2 .mul (.var "a") (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 3)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201356
  description := "RUBI 1.1.3.7 #36"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:36" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#36"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #8 -/
def rule37 : CRule where
  id := "integration.rubi_1_1_3_7_r8"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])))) (.pow (.var "x") (.int (-1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 201366
  description := "RUBI 1.1.3.7 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#8"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient]

/-- RUBI 1.1.3.7 #9 -/
def rule39 : CRule where
  id := "integration.rubi_1_1_3_7_r9"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))])) (.var "I1")) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201368
  description := "RUBI 1.1.3.7 #9"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#9"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #10 -/
def rule40 : CRule where
  id := "integration.rubi_1_1_3_7_r10"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "b", "n"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n")]
  priority := 201369
  description := "RUBI 1.1.3.7 #10"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#10"

/-- The heads `rule40` uses, with their registered meanings. -/
noncomputable def rule40.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.1.3.7 #44 -/
def rule41 : CRule where
  id := "integration.rubi_1_1_3_7_r44"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.app2 .add (.fn "Pq" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.pow (.var "x") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))]))) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
    .ge (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 201370
  description := "RUBI 1.1.3.7 #44"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:44" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#44"

/-- The heads `rule41` uses, with their registered meanings. -/
noncomputable def rule41.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.1.3.7 #14 -/
def rule48 : CRule where
  id := "integration.rubi_1_1_3_7_r14"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .mul (.var "a1") (.var "a2")) (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))))]
  independent := ["a1", "b1", "n", "p", "a2", "b2"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a1") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "a2") (.int 0)),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)]
  priority := 201377
  description := "RUBI 1.1.3.7 #14"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m#14"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S1_1_3_7
