module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_2_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.7 #1 -/
def rule1 : CRule where
  id := "integration.release4173_1_2_2_7_r1"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "q"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 4),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202576
  description := "Rubi 4.17.3.0 1.2.2.7 #1"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #2 -/
def rule2 : CRule where
  id := "integration.release4173_1_2_2_7_r2"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.var "q"))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 4),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202577
  description := "Rubi 4.17.3.0 1.2.2.7 #2"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #3 -/
def rule3 : CRule where
  id := "integration.release4173_1_2_2_7_r3"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "e"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "q") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "q") (.int 1))))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.ge (.int 4) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202578
  description := "Rubi 4.17.3.0 1.2.2.7 #3"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #4 -/
def rule4 : CRule where
  id := "integration.release4173_1_2_2_7_r4"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.ge (.int 4) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202579
  description := "Rubi 4.17.3.0 1.2.2.7 #4"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #23 -/
def rule23 : CRule where
  id := "integration.release4173_1_2_2_7_r23"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202598
  description := "Rubi 4.17.3.0 1.2.2.7 #23"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #24 -/
def rule24 : CRule where
  id := "integration.release4173_1_2_2_7_r24"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202599
  description := "Rubi 4.17.3.0 1.2.2.7 #24"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#24"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #25 -/
def rule25 : CRule where
  id := "integration.release4173_1_2_2_7_r25"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ge (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202600
  description := "Rubi 4.17.3.0 1.2.2.7 #25"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#25"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #26 -/
def rule26 : CRule where
  id := "integration.release4173_1_2_2_7_r26"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202601
  description := "Rubi 4.17.3.0 1.2.2.7 #26"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#26"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #27 -/
def rule27 : CRule where
  id := "integration.release4173_1_2_2_7_r27"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202602
  description := "Rubi 4.17.3.0 1.2.2.7 #27"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#27"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- Rubi 4.17.3.0 1.2.2.7 #28 -/
def rule28 : CRule where
  id := "integration.release4173_1_2_2_7_r28"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202603
  description := "Rubi 4.17.3.0 1.2.2.7 #28"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#28"

/-- The heads `rule28` uses, with their registered meanings. -/
noncomputable def rule28.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #1 -/
def rule31 : CRule where
  id := "integration.rubi_1_2_2_7_r1"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.fn "Px" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202606
  description := "RUBI 1.2.2.7 #1"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:1" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#1"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 1.2.2.7 #32 -/
def rule32 : CRule where
  id := "integration.release4173_1_2_2_7_r32"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.fn "Px" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.int 2)))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202607
  description := "Rubi 4.17.3.0 1.2.2.7 #32"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#32"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- Rubi 4.17.3.0 1.2.2.7 #33 -/
def rule33 : CRule where
  id := "integration.release4173_1_2_2_7_r33"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1)))) (.int 1))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.int 1)) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202608
  description := "Rubi 4.17.3.0 1.2.2.7 #33"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#33"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.2.2.7 #34 -/
def rule34 : CRule where
  id := "integration.release4173_1_2_2_7_r34"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1)))) (.int 1))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.int 1)) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["f", "m", "d", "e", "q", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202609
  description := "Rubi 4.17.3.0 1.2.2.7 #34"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#34"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.7 #21 -/
def rule35 : CRule where
  id := "integration.rubi_1_2_2_7_r21"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "m") (.int 1))))))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202610
  description := "RUBI 1.2.2.7 #21"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:21" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#21"

/-- The heads `rule35` uses, with their registered meanings. -/
noncomputable def rule35.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #22 -/
def rule36 : CRule where
  id := "integration.rubi_1_2_2_7_r22"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "a")) (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "c")) (.var "d")) (.app2 .add (.var "m") (.int 1))))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "c"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202611
  description := "RUBI 1.2.2.7 #22"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:22" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#22"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #23 -/
def rule37 : CRule where
  id := "integration.rubi_1_2_2_7_r23"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.int 2)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "m") (.int 3)))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202612
  description := "RUBI 1.2.2.7 #23"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#23"

/-- The heads `rule37` uses, with their registered meanings. -/
noncomputable def rule37.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #24 -/
def rule38 : CRule where
  id := "integration.rubi_1_2_2_7_r24"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "a")) (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "d")) (.app2 .add (.var "m") (.int 3)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e")) (.app2 .add (.var "m") (.int 3))) (.pow (.var "x") (.int 4))))))]
  independent := ["m", "d", "e", "a", "c"]
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202613
  description := "RUBI 1.2.2.7 #24"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#24"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #43 -/
def rule47 : CRule where
  id := "integration.rubi_1_2_2_7_r43"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202622
  description := "RUBI 1.2.2.7 #43"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:43" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#43"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

/-- Rubi 4.17.3.0 1.2.2.7 #48 -/
def rule48 : CRule where
  id := "integration.release4173_1_2_2_7_r48"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Pr" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1))))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pr" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 202623
  description := "Rubi 4.17.3.0 1.2.2.7 #48"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#48"

/-- The heads `rule48` uses, with their registered meanings. -/
noncomputable def rule48.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

/-- RUBI 1.2.2.7 #7 -/
def listRule7 : CRule where
  id := "integration.rubi_1_2_2_7_r7"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202635
  description := "RUBI 1.2.2.7 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:7" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#7"

/-- The heads `listRule7` uses, with their registered meanings. -/
noncomputable def listRule7.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.2.7 #8 -/
def listRule8 : CRule where
  id := "integration.rubi_1_2_2_7_r8"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202636
  description := "RUBI 1.2.2.7 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:8" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#8"

/-- The heads `listRule8` uses, with their registered meanings. -/
noncomputable def listRule8.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.2.7 #17 -/
def listRule17 : CRule where
  id := "integration.rubi_1_2_2_7_r17"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))))]
  independent := ["d", "e", "q", "a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202645
  description := "RUBI 1.2.2.7 #17"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#17"

/-- The heads `listRule17` uses, with their registered meanings. -/
noncomputable def listRule17.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.2.7 #18 -/
def listRule18 : CRule where
  id := "integration.rubi_1_2_2_7_r18"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))))))]
  independent := ["d", "e", "q", "a", "c", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202646
  description := "RUBI 1.2.2.7 #18"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#18"

/-- The heads `listRule18` uses, with their registered meanings. -/
noncomputable def listRule18.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.2.2.7 #25 -/
def listRule25 : CRule where
  id := "integration.rubi_1_2_2_7_r25"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "q"))) (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "q"))))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 4),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202647
  description := "RUBI 1.2.2.7 #25"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:25" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#25"

/-- The heads `listRule25` uses, with their registered meanings. -/
noncomputable def listRule25.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #26 -/
def listRule26 : CRule where
  id := "integration.rubi_1_2_2_7_r26"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e")))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.var "q"))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 4),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202648
  description := "RUBI 1.2.2.7 #26"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#26"

/-- The heads `listRule26` uses, with their registered meanings. -/
noncomputable def listRule26.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #27 -/
def listRule27 : CRule where
  id := "integration.rubi_1_2_2_7_r27"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "e"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "q") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "q") (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "q") (.int 1))))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.ge (.int 4) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202649
  description := "RUBI 1.2.2.7 #27"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#27"

/-- The heads `listRule27` uses, with their registered meanings. -/
noncomputable def listRule27.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #28 -/
def listRule28 : CRule where
  id := "integration.rubi_1_2_2_7_r28"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e")))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "q") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.var "c")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")))) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2))))) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 5))) (.pow (.var "x") (.int 4))))))]
  independent := ["d", "e", "q", "a", "c"]
  conditions := [.ge (.int 4) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202650
  description := "RUBI 1.2.2.7 #28"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:28" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#28"

/-- The heads `listRule28` uses, with their registered meanings. -/
noncomputable def listRule28.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #35 -/
def listRule35 : CRule where
  id := "integration.rubi_1_2_2_7_r35"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202655
  description := "RUBI 1.2.2.7 #35"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#35"

/-- The heads `listRule35` uses, with their registered meanings. -/
noncomputable def listRule35.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #36 -/
def listRule36 : CRule where
  id := "integration.rubi_1_2_2_7_r36"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202656
  description := "RUBI 1.2.2.7 #36"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#36"

/-- The heads `listRule36` uses, with their registered meanings. -/
noncomputable def listRule36.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #37 -/
def listRule37 : CRule where
  id := "integration.rubi_1_2_2_7_r37"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ge (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202657
  description := "RUBI 1.2.2.7 #37"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:37" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#37"

/-- The heads `listRule37` uses, with their registered meanings. -/
noncomputable def listRule37.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #38 -/
def listRule38 : CRule where
  id := "integration.rubi_1_2_2_7_r38"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.pow (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "d")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.app2 .root (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 2)))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202658
  description := "RUBI 1.2.2.7 #38"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:38" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#38"

/-- The heads `listRule38` uses, with their registered meanings. -/
noncomputable def listRule38.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #39 -/
def listRule39 : CRule where
  id := "integration.rubi_1_2_2_7_r39"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202659
  description := "RUBI 1.2.2.7 #39"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#39"

/-- The heads `listRule39` uses, with their registered meanings. -/
noncomputable def listRule39.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.2.2.7 #40 -/
def listRule40 : CRule where
  id := "integration.rubi_1_2_2_7_r40"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "P4x" (.args [(.pow (.var "x") (.int 2))])) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "d")) (.var "e"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "e") (.int 2)))) (.pow (.pow (.var "e") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.var "e")) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202660
  description := "RUBI 1.2.2.7 #40"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#40"

/-- The heads `listRule40` uses, with their registered meanings. -/
noncomputable def listRule40.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

end

end OSR.Rubi.S1_2_2_7
