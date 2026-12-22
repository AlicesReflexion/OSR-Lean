module

public import OSR.HeadSemantics
public import OSR.Heads.AppellF1
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec): stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_5_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.5.3.1 #11 -/
def rule11 : CRule where
  id := "integration.rubi_4_5_3_1_r11"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "A")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .root (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.var "A") (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "f")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "A") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.var "b") (.var "B"))) (.int (-1)))) (.var "m"))) (.int (-1)))) (.head ⟨"rubi1", "AppellF1"⟩ (.args [(.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.int (-1)) (.var "m")), (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))), (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.int 2) (.var "A")) (.int (-1)))), (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "A") (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.int (-1))))])))
  independent := ["e", "f", "a", "b", "m", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.pow (.var "A") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "B") (.int 2)))) (.int 0),
    .nint (.app2 .mul (.int 2) (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205228
  description := "RUBI 4.5.3.1 #11"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):11" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := [OSR.Heads.appellF1]

end

end OSR.Rubi.S4_5_3_1
