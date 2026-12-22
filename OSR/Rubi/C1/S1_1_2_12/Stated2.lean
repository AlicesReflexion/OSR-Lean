module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_2_12

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.12 #16 -/
def rule14 : CRule where
  id := "integration.rubi_1_1_2_12_r16"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Pq" (.args [(.var "x")]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "x") (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))]))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["m", "a", "b", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .gt (.var "m") (.int (-2)),
    .nint (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))])) (.int 0)]
  priority := 200958
  description := "RUBI 1.1.2.12 #16"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p:16" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.12 P(x) (c+d x)^n (a+b x^2)^p.m#16"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent, OSR.Heads.finiteSum]

end

end OSR.Rubi.S1_1_2_12
