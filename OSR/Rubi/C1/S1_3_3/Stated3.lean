module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.3 P(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_3_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #34 -/
def rule1 : CRule where
  id := "integration.rubi_1_3_4_r34"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "p"))))]
  independent := ["c", "m", "u0", "u1", "un", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203097
  description := "RUBI 1.3.4 #34"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:34" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#34"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.4 #50 -/
def rule4 : CRule where
  id := "integration.rubi_1_3_4_r50"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "Pq" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["u0", "u1", "un", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203100
  description := "RUBI 1.3.4 #50"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:50" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#50"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.4 #51 -/
def rule5 : CRule where
  id := "integration.rubi_1_3_4_r51"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.app2 .mul (.var "u2") (.pow (.var "x") (.app2 .mul (.int 2) (.var "un"))))) (.var "p"))))]
  independent := ["d", "m", "u0", "u1", "un", "u2", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u1") (.int 0),
    .ne (.var "u2") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203101
  description := "RUBI 1.3.4 #51"
  provenance := migrated "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions:51" "1 Algebraic functions/1.3 Miscellaneous/1.3.4 Normalizing algebraic functions.m#51"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.3 #6 -/
def rule8 : CRule where
  id := "integration.rubi_1_3_3_p_r6"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.fn "Pn" (.args [(.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))])) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "x") (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [(.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1)))])) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203104
  description := "RUBI 1.3.3 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#6"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 1.3.3 #9 -/
def rule14 : CRule where
  id := "integration.rubi_1_3_3_p_r9"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.pow (.var "x") (.int 2))])) (.var "p"))))]
  independent := ["p"]
  conditions := [.gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.pow (.var "x") (.int 2))]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])]
  priority := 203107
  description := "RUBI 1.3.3 #9"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:9" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#9"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.3 #11 -/
def rule16 : CRule where
  id := "integration.rubi_1_3_3_r11"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.int 0) (.var "p")]
  priority := 203109
  description := "RUBI 1.3.3 #11"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:11" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#11"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.3 #12 -/
def rule17 : CRule where
  id := "integration.rubi_1_3_3_p_r12"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.var "p") (.int 1)]
  priority := 203110
  description := "RUBI 1.3.3 #12"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:12" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#12"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.3 #13 -/
def rule18 : CRule where
  id := "integration.rubi_1_3_3_p_r13"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "Px" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .int (.var "p"),
    .gt (.var "p") (.int 0)]
  priority := 203111
  description := "RUBI 1.3.3 #13"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p:13" "1 Algebraic functions/1.3 Polynomial products/1.3.3 P(x)^p.m#13"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

end

end OSR.Rubi.S1_3_3
