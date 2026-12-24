module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.1 (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_2_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.1 #18 -/
def rule43 : CRule where
  id := "integration.rubi_1_2_2_1_r18"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.fn "k" (.args [(.var "p")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202213
  description := "RUBI 1.2.2.1 #18"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#18"

/-- The heads `rule43` uses, with their registered meanings. -/
noncomputable def rule43.heads : List OSR.HeadSem := []

/-- RUBI 1.2.2.1 #19 -/
def listRule19 : CRule where
  id := "integration.rubi_1_2_2_1_r19"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "P4" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 0)])) (.app2 .mul (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 4)) (.pow (.app2 .mul (.int 256) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 3))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.pow (.app2 .mul (.int 8) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)]))) (.int (-1))))) (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 2))) (.pow (.app2 .mul (.int 8) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)]))) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.pow (.var "x") (.int 4)))) (.var "p")))]
  substs := [("I1", (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])) (.pow (.app2 .mul (.int 4) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)]))) (.int (-1)))) (.var "x")))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [])) (.int 4),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 0),
    .ne (.var "p") (.int 2),
    .ne (.var "p") (.int 3),
    .eq (.app2 .add (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 3)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])))) (.app2 .mul (.app2 .mul (.int 8) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 1)]))) (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 4)])) (.int 2)))) (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P4" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 202218
  description := "RUBI 1.2.2.1 #19"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#19"

/-- The heads `listRule19` uses, with their registered meanings. -/
noncomputable def listRule19.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

end

end OSR.Rubi.S1_2_2_1
