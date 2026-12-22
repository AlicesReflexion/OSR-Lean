module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.2.1 (a+b tan)^m (c+d tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_3_2_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.2.1 #17 -/
def rule20 : CRule where
  id := "integration.rubi_4_3_2_1_r17"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "d"))) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "d"))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "m", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .nint (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204754
  description := "RUBI 4.3.2.1 #17"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:17" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#17"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 4.3.2.1 #55 -/
def rule59 : CRule where
  id := "integration.rubi_4_3_2_1_r55"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:55"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .nint (.var "m"),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204793
  description := "RUBI 4.3.2.1 #55"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:55" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#55"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := []

/-- RUBI 4.3.2.1 #56 -/
def rule60 : CRule where
  id := "integration.rubi_4_3_2_1_r56"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "e", "f", "m", "c", "d", "p", "n"]
  conditions := [.nint (.var "n"),
    .nint (.var "m"),
    .int (.fn "k" (.args [(.var "n")])),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204794
  description := "RUBI 4.3.2.1 #56"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:56" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#56"

/-- The heads `rule60` uses, with their registered meanings. -/
noncomputable def rule60.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_3_2_1
