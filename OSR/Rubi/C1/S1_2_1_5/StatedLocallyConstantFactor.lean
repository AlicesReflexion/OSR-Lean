module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.2.1.5: a locally constant factor taken out of the integral (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_5

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 1.2.1.5 #26 -/
def rule5 : CRule where
  id := "integration.rubi_1_2_1_5_r26"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .mul (.int 4) (.var "c")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["g", "h", "m", "a", "b", "c", "p", "d", "e", "f", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  priority := 202043
  description := "RUBI 1.2.1.5 #26"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:26" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#26"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := []

/-- RUBI 1.2.1.5 #27 -/
def rule6 : CRule where
  id := "integration.rubi_1_2_1_5_r27"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.app2 .mul (.pow (.app2 .mul (.int 4) (.var "c")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))))]
  independent := ["g", "h", "m", "a", "b", "c", "p", "d", "f", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  priority := 202044
  description := "RUBI 1.2.1.5 #27"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:27" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#27"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S1_2_1_5
