module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticPi
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin): stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_3_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.3.1 #39 -/
def rule39 : CRule where
  id := "integration.rubi_4_1_3_1_r39"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "A")) (.pow (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticPi"⟩ (.args [(.int (-1)), (.app2 .mul (.int (-1)) (.app1 .arcsin (.app2 .mul (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.int 1) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int (-1)))))), (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b")))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["A", "B", "e", "f", "a", "b"]
  conditions := [.gt (.var "b") (.int 0),
    .gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int 0),
    .eq (.var "A") (.var "B"),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .gt (.pow (.var "a") (.int 2)) (.int 0)]
  priority := 204207
  description := "RUBI 4.1.3.1 #39"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):39" "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#39"

/-- The heads `rule39` uses, with their registered meanings. -/
noncomputable def rule39.heads : List OSR.HeadSem := [OSR.Heads.ellipticPi]

end

end OSR.Rubi.S4_1_3_1
