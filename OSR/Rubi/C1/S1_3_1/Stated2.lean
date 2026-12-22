module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.1 u (a+b x+c x^2+d x^3)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.1 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_3_1_u_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "Px" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "x") (.var "p"))) (.pow (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.var "x"))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .eq (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 0),
    .nint (.var "p"),
    .int (.fn "k" (.args [(.var "p")]))]
  priority := 203057
  description := "RUBI 1.3.1 #1"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:1" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #6 -/
def rule6 : CRule where
  id := "integration.rubi_1_3_1_r6"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.var "x"))) (.var "p")) (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203062
  description := "RUBI 1.3.1 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #7 -/
def rule7 : CRule where
  id := "integration.rubi_1_3_1_r7"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.var "x"))) (.var "p")) (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.var "x"))) (.var "p")) (.pow (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0)]
  priority := 203063
  description := "RUBI 1.3.1 #7"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:7" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#7"

/-- The heads `rule7` uses, with their registered meanings. -/
noncomputable def rule7.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #8 -/
def rule8 : CRule where
  id := "integration.rubi_1_3_1_r8"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:8"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2))) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.int (-1))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 3)))) (.var "p")))]
  substs := [("I1", (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.int (-1)))) (.var "x")))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .eq (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203064
  description := "RUBI 1.3.1 #8"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:8" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#8"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #9 -/
def rule9 : CRule where
  id := "integration.rubi_1_3_1_r9"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.int 3) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 9) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203065
  description := "RUBI 1.3.1 #9"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:9" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #10 -/
def rule10 : CRule where
  id := "integration.rubi_1_3_1_r10"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:10"
  shape := .antiderivRec; x := "x"
  body := (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 9) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 9) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x"))) (.var "p")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 2)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.int 3))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 18) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 27)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)])) (.int 2))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0)]
  priority := 203066
  description := "RUBI 1.3.1 #10"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:10" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #11 -/
def rule11 : CRule where
  id := "integration.rubi_1_3_1_r11"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 27) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.pow (.app2 .mul (.int 27) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x")) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.int (-1))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 3)))) (.var "p")))]
  substs := [("I1", (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.int (-1)))) (.var "x")))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203067
  description := "RUBI 1.3.1 #11"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:11" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.1 #20 -/
def rule20 : CRule where
  id := "integration.rubi_1_3_1_r20"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.fn "P3" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.var "f"))) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.int (-1)))) (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 9)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.app2 .mul (.app2 .mul (.int 27) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2)))) (.pow (.app2 .mul (.int 27) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))))) (.var "x")) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.int (-1))))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.var "x") (.int 3)))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)])) (.pow (.app2 .mul (.int 3) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.int (-1))))))]
  independent := ["e", "f", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [])) (.int 3),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P3" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203076
  description := "RUBI 1.3.1 #20"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:20" "1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

end

end OSR.Rubi.S1_3_1
