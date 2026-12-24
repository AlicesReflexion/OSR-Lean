module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.3.2: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S1_3_2
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.2 #2, for every value of e (b^2 - 4 a c)/a + 8 a d e/b with a square root. -/
def rule2_complexCoefficients : CRule where
  id := "integration.rubi_1_3_2_u_r2_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2"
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
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))]
  priority := 203078
  description := "RUBI 1.3.2 #2"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#2"

/-- The heads `rule2_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule2_complexCoefficients.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #3, for every value of d^2 + 8 a d e/b with a square root. -/
def rule3_complexCoefficients : CRule where
  id := "integration.rubi_1_3_2_u_r3_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3"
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
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))]
  priority := 203079
  description := "RUBI 1.3.2 #3"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#3"

/-- The heads `rule3_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule3_complexCoefficients.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #6, for every value of e (b^2 - 4 a c)/a + 8 a d e/b with a square root. -/
def rule6_complexCoefficients : CRule where
  id := "integration.rubi_1_3_2_r6_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6"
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
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))]
  priority := 203082
  description := "RUBI 1.3.2 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#6"

/-- The heads `rule6_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule6_complexCoefficients.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.2 #7, for every value of d^2 + 8 a d e/b with a square root. -/
def rule7_complexCoefficients : CRule where
  id := "integration.rubi_1_3_2_u_r7_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7"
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
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))]
  priority := 203083
  description := "RUBI 1.3.2 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#7"

/-- The heads `rule7_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule7_complexCoefficients.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end OSR.Rubi.S1_3_2
