module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_2_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.2.2 #15 -/
def rule16 : CRule where
  id := "integration.rubi_3_2_2_r15"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n"))) (.int (-1))))) (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))))]
  independent := ["A", "B", "e", "u0", "u1", "n", "v0", "v1", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .or (.ne (.app2 .add (.app2 .mul (.var "u1") (.var "v0")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "u0")) (.var "v1"))) (.int 0)) (.defined (.pow (.app2 .mul (.var "u1") (.pow (.var "v1") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))]
  offCutComplex := [(.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1))))]
  priority := 203590
  description := "RUBI 3.2.2 #15"
  provenance := migrated "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:15" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#15"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_2_2
