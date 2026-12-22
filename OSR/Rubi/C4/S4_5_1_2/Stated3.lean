module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticF
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.1.2 (d sec)^n (a+b sec)^m: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_5_1_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.2 #46 -/
def rule47 : CRule where
  id := "integration.rubi_4_5_1_2_r46"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:46"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1)))) (.int 2))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app1 .arcsin (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2)) (.int (-1))))), (.app2 .mul (.app2 .add (.var "a") (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205053
  description := "RUBI 4.5.1.2 #46"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:46" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#46"

/-- The heads `rule47` uses, with their registered meanings. -/
noncomputable def rule47.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

end

end OSR.Rubi.S4_5_1_2
