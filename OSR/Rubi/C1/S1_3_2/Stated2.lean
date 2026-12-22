module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_3_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.2 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_3_2_u_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 4)])) (.pow (.var "x") (.int 3)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 4)])) (.pow (.var "x") (.int 3)))) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 4),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 203077
  description := "RUBI 1.3.2 #1"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:1" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.2 #2 -/
def rule2 : CRule where
  id := "integration.rubi_1_3_2_u_r2"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203078
  description := "RUBI 1.3.2 #2"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #3 -/
def rule3 : CRule where
  id := "integration.rubi_1_3_2_u_r3"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203079
  description := "RUBI 1.3.2 #3"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #6 -/
def rule6 : CRule where
  id := "integration.rubi_1_3_2_r6"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["m", "a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203082
  description := "RUBI 1.3.2 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #7 -/
def rule7 : CRule where
  id := "integration.rubi_1_3_2_u_r7"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["m", "a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203083
  description := "RUBI 1.3.2 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #8 -/
def rule8 : CRule where
  id := "integration.rubi_1_3_2_u_r8"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.app2 .mul (.int 3) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.pow (.var "a") (.int 5)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 5))) (.pow (.var "x") (.int 5)))) (.var "p"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .eq (.var "c") (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))),
    .eq (.var "d") (.app2 .mul (.pow (.var "b") (.int 3)) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))),
    .eq (.var "e") (.app2 .mul (.pow (.var "b") (.int 4)) (.pow (.pow (.var "a") (.int 3)) (.int (-1)))),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))]
  priority := 203084
  description := "RUBI 1.3.2 #8"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:8" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #9 -/
def rule9 : CRule where
  id := "integration.rubi_1_3_2_r9"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "a") (.app2 .mul (.int 3) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.pow (.var "a") (.int 5)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 5))) (.pow (.var "x") (.int 5)))) (.var "p"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.var "p")) (.int (-1)))))]
  independent := ["m", "a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ne (.var "a") (.int 0),
    .eq (.var "c") (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))),
    .eq (.var "d") (.app2 .mul (.pow (.var "b") (.int 3)) (.pow (.pow (.var "a") (.int 2)) (.int (-1)))),
    .eq (.var "e") (.app2 .mul (.pow (.var "b") (.int 4)) (.pow (.pow (.var "a") (.int 3)) (.int (-1)))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")))]
  priority := 203085
  description := "RUBI 1.3.2 #9"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:9" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #14 -/
def rule14 : CRule where
  id := "integration.rubi_1_3_2_r14"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "P4" (.args [(.var "x")])) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int (-16)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x"))) (.int 2)) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-3)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 4))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 16) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 64)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 256) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 3))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 32)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.app2 .add (.app2 .mul (.int 3) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.int 256) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 4))) (.pow (.var "x") (.int 4))))) (.pow (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.var "x"))) (.int 4)) (.int (-1)))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.pow (.app2 .mul (.int 4) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1))))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [])) (.int 4),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.nint (.var "p")) (.ge (.int 0) (.var "p")),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 0),
    .eq (.app2 .add (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.app2 .mul (.app2 .mul (.int 8) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203090
  description := "RUBI 1.3.2 #14"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:14" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.2 #15 -/
def rule15 : CRule where
  id := "integration.rubi_1_3_2_r15"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 8) (.app2 .root (.var "e") (.int 2))) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 320) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 33) (.pow (.var "b") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.int 40) (.pow (.var "a") (.int 2))) (.var "e")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.pow (.int 5) (.int (-1)))) (.var "a")) (.var "c")) (.var "e")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 22) (.pow (.int 15) (.int (-1)))) (.var "b")) (.var "c")) (.var "e")) (.pow (.var "x") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))) (.var "e")) (.app2 .add (.app2 .mul (.int 5) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")))) (.pow (.var "x") (.int 4)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.int 3) (.int (-1)))) (.var "b")) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 5)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 6)))) (.app2 .mul (.pow (.var "e") (.int 3)) (.pow (.var "x") (.int 8)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 8) (.app2 .root (.var "e") (.int 2))) (.var "x")) (.int (-1)))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 320) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 33) (.pow (.var "b") (.int 2))) (.var "c")) (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.pow (.var "c") (.int 2)))) (.app2 .mul (.app2 .mul (.int 40) (.pow (.var "a") (.int 2))) (.var "e")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 22)) (.pow (.int 5) (.int (-1)))) (.var "a")) (.var "c")) (.var "e")) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 22) (.pow (.int 15) (.int (-1)))) (.var "b")) (.var "c")) (.var "e")) (.pow (.var "x") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))) (.var "e")) (.app2 .add (.app2 .mul (.int 5) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "e")))) (.pow (.var "x") (.int 4)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.int 3) (.int (-1)))) (.var "b")) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 5)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 6)))) (.app2 .mul (.pow (.var "e") (.int 3)) (.pow (.var "x") (.int 8))))]) (.args [(.var "x")]))) (.app2 .root (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int 2))))))
  independent := ["a", "b", "c", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.int 71) (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.int 100) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 1152) (.pow (.var "c") (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 125)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203091
  description := "RUBI 1.3.2 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:15" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.derivative]

end

end OSR.Rubi.S1_3_2
