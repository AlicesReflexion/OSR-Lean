module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.4 P(x) Q(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #1 -/
def rule1 : CRule where
  id := "integration.rubi_1_3_4_r1"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203118
  description := "RUBI 1.3.4 #1"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:1" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#1"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.4 #2 -/
def rule2 : CRule where
  id := "integration.rubi_1_3_4_r2"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203119
  description := "RUBI 1.3.4 #2"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:2" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#2"

/-- The heads `rule2` uses, with their registered meanings. -/
noncomputable def rule2.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.4 #3 -/
def rule3 : CRule where
  id := "integration.rubi_1_3_4_r3"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p", "q"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203120
  description := "RUBI 1.3.4 #3"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:3" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.4 #4 -/
def rule4 : CRule where
  id := "integration.rubi_1_3_4_r4"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "q"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p", "q"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203121
  description := "RUBI 1.3.4 #4"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:4" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#4"

/-- The heads `rule4` uses, with their registered meanings. -/
noncomputable def rule4.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.4 #5 -/
def rule5 : CRule where
  id := "integration.rubi_1_3_4_r5"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "Rn" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "q"))) (.pow (.fn "Rn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "r"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p", "q", "r"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203122
  description := "RUBI 1.3.4 #5"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:5" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#5"

/-- The heads `rule5` uses, with their registered meanings. -/
noncomputable def rule5.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.4 #6 -/
def rule6 : CRule where
  id := "integration.rubi_1_3_4_r6"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p"))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "q"))) (.pow (.fn "Rn" (.args [(.var "x")])) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))) (.pow (.fn "Qn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "q"))) (.pow (.fn "Rn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "r"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p", "q", "r"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Rn" (.args [(.var "x")]))]) (.args [])),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 203123
  description := "RUBI 1.3.4 #6"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#6"

/-- The heads `rule6` uses, with their registered meanings. -/
noncomputable def rule6.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.exponent]

/-- RUBI 1.3.4 #9 -/
def rule9 : CRule where
  id := "integration.rubi_1_3_4_r9"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "g"))) (.pow (.var "h") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))]
  independent := ["g", "h", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203124
  description := "RUBI 1.3.4 #9"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:9" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#9"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.4 #10 -/
def rule10 : CRule where
  id := "integration.rubi_1_3_4_r10"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.fn "Pn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "u1") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "Pn" (.args [(.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1))))])) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))]
  independent := ["u0", "u1", "m", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "u0") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203125
  description := "RUBI 1.3.4 #10"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:10" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 1.3.4 #11 -/
def rule11 : CRule where
  id := "integration.rubi_1_3_4_r11"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:11"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.fn "v" (.args [(.pow (.var "x") (.int 2))])) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)]))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.pow (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 2)])) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])))) (.pow (.var "x") (.int 4)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "x") (.pow (.app2 .root (.fn "v" (.args [(.pow (.var "x") (.int 2))])) (.int 2)) (.int (-1)))))]
  independent := ["d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)])) (.var "d")) (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.var "e"))) (.int 0),
    .gt (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 0)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.pow (.var "x") (.int 2))]))]) (.args [(.int 4)]))) (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 203126
  description := "RUBI 1.3.4 #11"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:11" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

end

end OSR.Rubi.S1_3_4
