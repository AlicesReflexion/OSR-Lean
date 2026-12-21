module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_2_6

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.2.6 #5 -/
def listRule5 : CRule where
  id := "integration.rubi_1_2_2_6_r5"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["d", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]
  priority := 202572
  description := "RUBI 1.2.2.6 #5"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.6 P(x) (d x)^m (a+b x^2+c x^4)^p.m#5"

/-- The heads `listRule5` uses, with their registered meanings. -/
noncomputable def listRule5.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S1_2_2_6
