module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_1_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.7 #23 -/
def rule23 : CRule where
  id := "integration.rubi_1_2_1_7_p_r23"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.fn "f" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "f" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "f" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "a"), (.var "b"), (.var "c"), (.var "p")]))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))))))]
  independent := ["d", "e", "m", "a", "b", "c", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 202140
  description := "RUBI 1.2.1.7 #23"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p:23" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 P(x) (d+e x)^m (a+b x+c x^2)^p.m#23"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S1_2_1_7
