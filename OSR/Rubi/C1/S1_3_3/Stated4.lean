module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.3 P(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_3_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #19 -/
def rule6 : CRule where
  id := "integration.rubi_1_3_3_r19"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "A" (.args [(.var "x")]))) (.var "p"))) (.pow (.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "B" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "R" (.args [(.var "x")])) (.app2 .add (.var "p") (.var "q")))) (.pow (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "A" (.args [(.var "x")]))), (.fn "R" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "p"))) (.pow (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "B" (.args [(.var "x")]))), (.fn "R" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "q"))))]
  independent := ["p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "R" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "A" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "B" (.args [(.var "x")]))]) (.args [])]
  priority := 203102
  description := "RUBI 1.3.3 #19"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#19"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polynomialQuotient]

/-- RUBI 1.3.3 #20 -/
def rule7 : CRule where
  id := "integration.rubi_1_3_3_r20"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "A" (.args [(.var "x")])))) (.pow (.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "B" (.args [(.var "x")]))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "R" (.args [(.var "x")])) (.app2 .add (.var "q") (.int 1)))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "A" (.args [(.var "x")]))), (.fn "R" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.app2 .mul (.fn "R" (.args [(.var "x")])) (.fn "B" (.args [(.var "x")]))), (.fn "R" (.args [(.var "x")]))]) (.args [(.var "x")])) (.var "q"))))]
  independent := ["q"]
  conditions := [.int (.var "q"),
    .gt (.int 0) (.var "q"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "R" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "A" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "B" (.args [(.var "x")]))]) (.args [])]
  priority := 203103
  description := "RUBI 1.3.3 #20"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:20" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#20"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polynomialQuotient]

/-- RUBI 1.3.3 #7 -/
def rule11 : CRule where
  id := "integration.rubi_1_3_3_p_r7"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")) (.fn "Qx" (.args [(.var "x")])))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.fn "Pn" (.args [(.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))])) (.var "p")) (.fn "Qx" (.args [(.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))]))))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qx" (.args [(.var "x")]))]) (.args []),
    .ne (.var "p") (.int 0)]
  priority := 203105
  description := "RUBI 1.3.3 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:7" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#7"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.3 #8 -/
def rule13 : CRule where
  id := "integration.rubi_1_3_3_r8"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p"))))]
  independent := ["p"]
  conditions := [.gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 203106
  description := "RUBI 1.3.3 #8"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:8" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#8"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.3 #10 -/
def rule15 : CRule where
  id := "integration.rubi_1_3_3_p_r10"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args [])]
  priority := 203108
  description := "RUBI 1.3.3 #10"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:10" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#10"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.3 #14 -/
def rule19 : CRule where
  id := "integration.rubi_1_3_3_p_r14"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.fn "Q6" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 3) (.app2 .mul (.int 3) (.var "p"))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.pow (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.int 2) (.pow (.int 3) (.int (-1))))))) (.pow (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)])) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["p"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [])) (.int 6),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 6)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 5)])) (.int 0),
    .eq (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.int 0),
    .eq (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Q6" (.args [(.var "x")]))]) (.args [(.int 6)])))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args [])]
  priority := 203112
  description := "RUBI 1.3.3 #14"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:14" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#14"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.imaginaryUnit]

/-- RUBI 1.3.3 #15 -/
def rule20 : CRule where
  id := "integration.rubi_1_3_3_p_r15"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.pow (.var "x") (.var "r")) (.fn "Px" (.args [(.var "x")]))) (.var "p")) (.fn "Fx" (.args [(.var "x")])))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "r") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "p") (.var "r"))) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))) (.fn "Fx" (.args [(.var "x")]))))]
  independent := ["r", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .nint (.var "p"),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 203113
  description := "RUBI 1.3.3 #15"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:15" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#15"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S1_3_3
