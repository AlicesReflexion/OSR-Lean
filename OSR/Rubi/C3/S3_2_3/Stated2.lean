module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.2.3 #15 -/
def rule21 : CRule where
  id := "integration.rubi_3_2_3_r15"; legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "w0") (.app2 .mul (.var "w1") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))))]
  independent := ["e", "f", "v0", "v1", "p", "w0", "w1", "q", "r", "s"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "w1") (.int 0)]
  priority := 203613
  description := "RUBI 3.2.3 #15"
  provenance := migrated "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:15" "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#15"

/-- The heads `rule21` uses, with their registered meanings. -/
noncomputable def rule21.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_2_3
