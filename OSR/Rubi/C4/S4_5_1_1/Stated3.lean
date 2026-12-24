module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticPi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.1.1 (a+b sec)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_5_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #14 -/
def rule15 : CRule where
  id := "integration.rubi_4_5_1_1_r14"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:14"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))), (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2)) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))]
  priority := 205001
  description := "RUBI 4.5.1.1 #14"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:14" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#14"

/-- The heads `rule15` uses, with their registered meanings. -/
noncomputable def rule15.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

/-- RUBI 4.5.1.1 #14 for `b > |a|`, away from `cos(c + d x) = 0`. -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_4_5_1_1_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:14"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))), (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.var "b") (.int 0),
    .gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))]
  priority := 205001
  description := "RUBI 4.5.1.1 #14"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:14" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#14"

/-- The heads `rule15_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule15_nondegenerate.heads : List OSR.HeadSem := rule15.heads

/-- RUBI 4.5.1.1 #18 -/
def rule19 : CRule where
  id := "integration.rubi_4_5_1_1_r18"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:18"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.var "a") (.int (-1)))), (.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2)) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "a") (.int (-1))))]
  priority := 205005
  description := "RUBI 4.5.1.1 #18"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:18" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#18"

/-- The heads `rule19` uses, with their registered meanings. -/
noncomputable def rule19.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

end

end OSR.Rubi.S4_5_1_1
