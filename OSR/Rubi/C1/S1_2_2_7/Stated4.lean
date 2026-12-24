module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticPi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S1_2_2_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.7 #13 -/
def rule13 : CRule where
  id := "integration.release4173_1_2_2_7_r13"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))))]))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "A")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B"))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))), (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))]
  priority := 202588
  description := "Rubi 4.17.3.0 1.2.2.7 #13"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- RUBI 1.2.2.7 #13 for `b² < 4 a c` or `b/a > 0`. -/
def rule13_nondegenerate : CRule where
  id := "integration.release4173_1_2_2_7_r13_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))))]))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))]
  priority := 202588
  description := "Rubi 4.17.3.0 1.2.2.7 #13"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#13"

/-- The heads `rule13_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule13_nondegenerate.heads : List OSR.HeadSem := rule13.heads

/-- Rubi 4.17.3.0 1.2.2.7 #14 -/
def rule14 : CRule where
  id := "integration.release4173_1_2_2_7_r14"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:14"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["A", "B", "d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))]
  priority := 202589
  description := "Rubi 4.17.3.0 1.2.2.7 #14"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#14"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- Rubi 4.17.3.0 1.2.2.7 #15 -/
def rule15 : CRule where
  id := "integration.release4173_1_2_2_7_r15"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))))]))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "A")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "B"))) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))), (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))]
  priority := 202590
  description := "Rubi 4.17.3.0 1.2.2.7 #15"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#15"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- RUBI 1.2.2.7 #15 for `d e > 0` and (`b² < 4 a c` or `b/a > 0`). -/
def rule15_nondegenerate : CRule where
  id := "integration.release4173_1_2_2_7_r15_nondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))))]))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.var "d") (.var "e")) (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))]
  priority := 202590
  description := "Rubi 4.17.3.0 1.2.2.7 #15"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#15"

/-- The heads `rule15_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule15_nondegenerate.heads : List OSR.HeadSem := rule15.heads

/-- Rubi 4.17.3.0 1.2.2.7 #16 -/
def rule16 : CRule where
  id := "integration.release4173_1_2_2_7_r16"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.pow (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 2))) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["A", "B", "d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.int 0) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))]
  priority := 202591
  description := "Rubi 4.17.3.0 1.2.2.7 #16"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#16"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- RUBI 1.2.2.7 #31 -/
def listRule31 : CRule where
  id := "integration.rubi_1_2_2_7_r31"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:31"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .mul (.pow (.var "A") (.int 2)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.var "B")) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "B")) (.int (-1)))))]))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))), (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))]
  priority := 202651
  description := "RUBI 1.2.2.7 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#31"

/-- The heads `listRule31` uses, with their registered meanings. -/
noncomputable def listRule31.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- RUBI 1.2.2.7 #31 for `B/A > 0`, `c d/e + a e/d > b`, and (`b² < 4 a c` or `b/a > 0`). -/
def listRule31_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_7_r31_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:31"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .mul (.pow (.var "A") (.int 2)) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.var "B")) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .add (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "A")) (.pow (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "B")) (.int (-1)))))]))))
  independent := ["A", "B", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.var "b")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))]
  priority := 202651
  description := "RUBI 1.2.2.7 #31"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#31"

/-- The heads `listRule31_nondegenerate` uses, with their registered meanings. -/
noncomputable def listRule31_nondegenerate.heads : List OSR.HeadSem := listRule31.heads

/-- RUBI 1.2.2.7 #32 -/
def listRule32 : CRule where
  id := "integration.rubi_1_2_2_7_r32"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .mul (.pow (.var "A") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.var "B")) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["A", "B", "d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.int 2)))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.int (-1))))]
  priority := 202652
  description := "RUBI 1.2.2.7 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:32" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#32"

/-- The heads `listRule32` uses, with their registered meanings. -/
noncomputable def listRule32.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- RUBI 1.2.2.7 #32 for `B/A > 0` and `c d/e + a e/d > 0`. -/
def listRule32_nondegenerate : CRule where
  id := "integration.rubi_1_2_2_7_r32_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:32"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e")))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2)) (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.var "A") (.var "e"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .mul (.app2 .mul (.pow (.var "A") (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "B") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "e"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "d")) (.var "e")) (.var "A")) (.var "B")) (.int (-1)))), (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 2)) (.var "x")))), (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))]))))
  independent := ["A", "B", "d", "e", "a", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "A") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "B") (.int 2)))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.var "B") (.pow (.var "A") (.int (-1)))) (.int 0),
    .gt (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.pow (.var "d") (.int (-1))))) (.int 0)]
  priority := 202652
  description := "RUBI 1.2.2.7 #32"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p:32" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m#32"

/-- The heads `listRule32_nondegenerate` uses, with their registered meanings. -/
noncomputable def listRule32_nondegenerate.heads : List OSR.HeadSem := listRule32.heads

end

end OSR.Rubi.S1_2_2_7
