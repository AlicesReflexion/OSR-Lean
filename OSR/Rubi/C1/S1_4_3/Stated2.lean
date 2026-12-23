module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.4.3 Miscellaneous algebraic functions: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_4_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.3 #26 -/
def rule33 : CRule where
  id := "integration.rubi_1_3_3_r26"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int 2))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args [])))) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .root (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .root (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "m", "b", "a", "e"]
  conditions := [.eq (.var "e") (.pow (.var "b") (.int 2)),
    .gt (.var "a") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203261
  description := "RUBI 1.3.3 #26"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:26" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#26"

/-- The heads `rule33` uses, with their registered meanings. -/
noncomputable def rule33.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- RUBI 1.3.3 #42 -/
def rule56 : CRule where
  id := "integration.rubi_1_3_3_r42"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.pow (.var "d") (.int 3)) (.pow (.var "x") (.int 3)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p"))) (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.pow (.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1))))))]
  independent := ["m", "c", "d", "q", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .int (.var "m"),
    .rat (.var "p"),
    .eq (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int 3),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203283
  description := "RUBI 1.3.3 #42"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:42" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#42"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.denominator]

/-- RUBI 1.3.3 #43 -/
def rule57 : CRule where
  id := "integration.rubi_1_3_3_r43"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.pow (.var "d") (.int 3)) (.pow (.var "x") (.int 3)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p"))) (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.var "x"))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1))))))]
  independent := ["c", "d", "q", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .rat (.var "p"),
    .eq (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int 3),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203284
  description := "RUBI 1.3.3 #43"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:43" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#43"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.denominator]

/-- RUBI 1.3.3 #44 -/
def rule58 : CRule where
  id := "integration.rubi_1_3_3_r44"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 3))) (.pow (.var "x") (.int 3)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p"))) (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.var "q")) (.int (-1))))))]
  independent := ["m", "c", "d", "e", "q", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e"))) (.int 0),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .int (.var "m"),
    .rat (.var "p"),
    .eq (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int 3),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]
  priority := 203285
  description := "RUBI 1.3.3 #44"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:44" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#44"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.denominator]

/-- RUBI 1.3.3 #45 -/
def rule59 : CRule where
  id := "integration.rubi_1_3_3_r45"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.pow (.var "c") (.int 3)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 3))) (.pow (.var "x") (.int 3)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.var "p"))) (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.var "q")) (.int (-1))))))]
  independent := ["c", "d", "e", "q", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .eq (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e"))) (.int 0),
    .int (.var "q"),
    .gt (.int 0) (.var "q"),
    .rat (.var "p"),
    .eq (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.int 3),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")))]
  priority := 203286
  description := "RUBI 1.3.3 #45"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:45" "1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions.m#45"

/-- The heads `rule59` uses, with their registered meanings. -/
noncomputable def rule59.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.denominator]

end

end OSR.Rubi.S1_4_3
