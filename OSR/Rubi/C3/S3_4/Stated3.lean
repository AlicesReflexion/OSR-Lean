module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.4 u (a+b log(c (d+e x^m)^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.4 #5 -/
def rule8 : CRule where
  id := "integration.rubi_3_4_r5"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))]
  independent := ["a", "b", "c", "v0", "v1", "vn", "p", "q"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203686
  description := "RUBI 3.4 #5"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:5" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#5"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #12 -/
def rule16 : CRule where
  id := "integration.rubi_3_4_r12"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))))]
  independent := ["f", "m", "a", "b", "c", "v0", "v1", "vn", "p", "q"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203694
  description := "RUBI 3.4 #12"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:12" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#12"

/-- The heads `rule16` uses, with their registered meanings. -/
noncomputable def rule16.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #16 -/
def rule20 : CRule where
  id := "integration.rubi_3_4_r16"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))))]
  independent := ["u0", "u1", "r", "a", "b", "c", "v0", "v1", "vn", "p", "q"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203698
  description := "RUBI 3.4 #16"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:16" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#16"

/-- The heads `rule20` uses, with their registered meanings. -/
noncomputable def rule20.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #19 -/
def rule24 : CRule where
  id := "integration.rubi_3_4_r19"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))))]
  independent := ["h", "m", "u0", "u1", "r", "a", "b", "c", "v0", "v1", "vn", "p", "q"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203702
  description := "RUBI 3.4 #19"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:19" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#19"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #21 -/
def rule29 : CRule where
  id := "integration.rubi_3_4_r21"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))))]
  independent := ["u0", "u1", "un", "r", "a", "b", "c", "v0", "v1", "vn", "p", "q"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203707
  description := "RUBI 3.4 #21"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:21" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#21"

/-- The heads `rule29` uses, with their registered meanings. -/
noncomputable def rule29.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #26 -/
def rule36 : CRule where
  id := "integration.rubi_3_4_r26"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.pow (.var "x") (.var "un")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.pow (.var "x") (.var "vn")))) (.var "p")))))) (.var "q"))))]
  independent := ["h", "m", "u0", "u1", "un", "r", "a", "b", "c", "v0", "v1", "vn", "p", "q"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "un") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "vn") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203713
  description := "RUBI 3.4 #26"
  provenance := migrated "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:26" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#26"

/-- The heads `rule36` uses, with their registered meanings. -/
noncomputable def rule36.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_4
