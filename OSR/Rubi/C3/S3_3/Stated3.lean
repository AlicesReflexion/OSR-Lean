module

public import OSR.HeadSemantics
public import OSR.Heads.PolyLog
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.3 u (a+b log(c (d+e x)^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.3 #3 -/
def rule3 : CRule where
  id := "integration.rubi_3_3_r3"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e")) (.pow (.var "x") (.var "n")))]))) (.pow (.var "n") (.int (-1))))
  independent := ["c", "d", "e", "n"]
  conditions := [.eq (.app2 .mul (.var "c") (.var "d")) (.int 1),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))]
  priority := 203617
  description := "RUBI 3.3 #3"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:3" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#3"

/-- The heads `rule3` uses, with their registered meanings. -/
noncomputable def rule3.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.3 #41 -/
def rule51 : CRule where
  id := "integration.rubi_3_3_r41"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:41"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))))))) (.pow (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))) (.app1 .ln (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))) (.pow (.app1 .ln (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.int 2)))) (.app2 .mul (.app2 .add (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "a") (.int (-1)))))])))) (.app2 .mul (.app2 .add (.app1 .ln (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app1 .ln (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))])))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))])))) (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))])))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "a") (.int (-1)))))])))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1)))))])))) (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))])))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1)))),
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))),
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x")) (.pow (.var "c") (.int (-1)))),
    (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))),
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))),
    (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))]
  priority := 203664
  description := "RUBI 3.3 #41"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:41" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#41"

/-- The heads `rule51` uses, with their registered meanings. -/
noncomputable def rule51.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

/-- RUBI 3.3 #48 -/
def rule58 : CRule where
  id := "integration.rubi_3_3_r48"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:48"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x")))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "k"), (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "d") (.int (-1))))])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["k", "h", "i", "a", "b", "c", "d", "e", "n", "p", "f", "g"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "g") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "i"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 203671
  description := "RUBI 3.3 #48"
  provenance := migrated "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:48" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#48"

/-- The heads `rule58` uses, with their registered meanings. -/
noncomputable def rule58.heads : List OSR.HeadSem := [OSR.Heads.polyLog]

end

end OSR.Rubi.S3_3
