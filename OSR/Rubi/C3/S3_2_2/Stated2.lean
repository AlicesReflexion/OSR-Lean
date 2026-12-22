module

public import OSR.HeadSemantics
public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_2_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.2.2 #18 -/
def rule20 : CRule where
  id := "integration.rubi_3_2_2_r18"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.fn "P2x" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.pow (.var "a") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.pow (.var "c") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["m", "A", "B", "e", "a", "b", "c", "d", "n", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 203593
  description := "RUBI 3.2.2 #18"
  provenance := migratedList "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:18" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#18"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

/-- RUBI 3.2.2 #19 -/
def rule21 : CRule where
  id := "integration.rubi_3_2_2_r19"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.fn "P2x" (.args [(.var "x")])) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.pow (.var "a") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)]))))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 1)])))) (.app2 .mul (.pow (.var "c") (.int 2)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)])))) (.pow (.var "x") (.int 2)))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["m", "A", "B", "e", "a", "b", "n", "c", "d", "mn", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args []),
    .eq (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [])) (.int 2),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "P2x" (.args [(.var "x")]))]) (.args [(.int 2)])) (.int 0),
    .eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "mn") (.int 0)]
  priority := 203594
  description := "RUBI 3.2.2 #19"
  provenance := migratedList "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:19" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#19"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.coefficient, OSR.Heads.exponent]

end

end OSR.Rubi.S3_2_2
