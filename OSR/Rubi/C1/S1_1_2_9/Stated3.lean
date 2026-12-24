module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticPi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_1_2_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.2.9 #162 -/
def rule94 : CRule where
  id := "integration.rubi_1_1_2_9_r162"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:162"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "g"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2))))) (.int (-1)))), (.app1 .arcsin (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.int (-1))))), (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "g"))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2))))) (.int (-1))))])))
  independent := ["d", "e", "f", "g", "a", "c"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))), (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c")) (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "g"))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1))))]
  priority := 200909
  description := "RUBI 1.1.2.9 #162"
  provenance := migratedList "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:162" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#162"

/-- The heads `rule94` uses, with their registered meanings. -/
noncomputable def rule94.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

end

end OSR.Rubi.S1_1_2_9
