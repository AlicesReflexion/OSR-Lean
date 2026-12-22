module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.Identity
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.3.4 P(x) Q(x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.3.4 #17 -/
def rule17 : CRule where
  id := "integration.rubi_1_3_4_p_r17"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.fn "Qn" (.args [(.var "x")])))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 203132
  description := "RUBI 1.3.4 #17"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:17" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#17"

/-- The heads `rule17` uses, with their registered meanings. -/
noncomputable def rule17.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.identity, OSR.Heads.derivative]

/-- RUBI 1.3.4 #18 -/
def rule18 : CRule where
  id := "integration.rubi_1_3_4_p_r18"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.pow (.fn "Qn" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))) (.var "I1")))
  integrals := [("I1", (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "p") (.int (-1)),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))),
    .pred ⟨"osr1", "identity"⟩ "x" (.args [(.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .add (.fn "Pm" (.args [(.var "x")])) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")]))))]) (.args [(.var "x")])), (.int 0)]) (.args []),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203133
  description := "RUBI 1.3.4 #18"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:18" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#18"

/-- The heads `rule18` uses, with their registered meanings. -/
noncomputable def rule18.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.identity, OSR.Heads.derivative]

/-- RUBI 1.3.4 #19 -/
def rule19 : CRule where
  id := "integration.rubi_1_3_4_r19"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.fn "Qn" (.args [(.var "x")])))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.fn "Qn" (.args [(.var "x")])) (.int (-1)))))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 203134
  description := "RUBI 1.3.4 #19"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:19" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#19"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.derivative]

/-- RUBI 1.3.4 #20 -/
def rule20 : CRule where
  id := "integration.rubi_1_3_4_p_r20"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.pow (.fn "Qn" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.var "p") (.int 1))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .ne (.var "p") (.int (-1)),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 203135
  description := "RUBI 1.3.4 #20"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:20" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#20"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.derivative]

/-- RUBI 1.3.4 #21 -/
def rule21 : CRule where
  id := "integration.rubi_1_3_4_p_r21"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Pm" (.args [(.var "x")])) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.pow (.var "x") (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])))) (.int 1)))) (.pow (.fn "Qn" (.args [(.var "x")])) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []))]))) (.fn "Pm" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))]))) (.pow (.var "x") (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])))))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])))) (.int 1)) (.fn "Qn" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.var "x")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [(.var "x")])))))) (.pow (.fn "Qn" (.args [(.var "x")])) (.var "p"))))]
  independent := ["p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args []),
    .gt (.int (-1)) (.var "p"),
    .gt (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.int 1),
    .gt (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.int 1)) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])),
    .gt (.int 0) (.app2 .add (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qn" (.args [(.var "x")]))]) (.args [])) (.var "p"))) (.int 1)),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pm" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 203136
  description := "RUBI 1.3.4 #21"
  provenance := migratedList "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p:21" "1 Algebraic functions/1.3 Polynomial products/1.3.4 P(x) Q(x)^p.m#21"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.derivative]

end

end OSR.Rubi.S1_3_4
