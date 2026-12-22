module

public import OSR.HeadSemantics
public import OSR.Heads.EllipticE
public import OSR.Heads.EllipticF
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.1.1 (a+b sin)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_1_1

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #7 -/
def rule8 : CRule where
  id := "integration.rubi_4_1_1_1_r7"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:7"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.int 2)])))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 203843
  description := "RUBI 4.1.1.1 #7"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:7" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#7"

/-- The heads `rule8` uses, with their registered meanings. -/
noncomputable def rule8.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 4.1.1.1 #8 -/
def rule9 : CRule where
  id := "integration.rubi_4_1_1_1_r8"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.int 2)])))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 203844
  description := "RUBI 4.1.1.1 #8"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:8" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#8"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 4.1.1.1 #20 -/
def rule23 : CRule where
  id := "integration.rubi_4_1_1_1_r20"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203856
  description := "RUBI 4.1.1.1 #20"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:20" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#20"

/-- The heads `rule23` uses, with their registered meanings. -/
noncomputable def rule23.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 4.1.1.1 #21 -/
def rule24 : CRule where
  id := "integration.rubi_4_1_1_1_r21"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 2))) (.pow (.var "d") (.int (-1)))) (.head ⟨"rubi1", "EllipticE"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203857
  description := "RUBI 4.1.1.1 #21"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:21" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#21"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.ellipticE]

/-- RUBI 4.1.1.1 #24 -/
def rule31 : CRule where
  id := "integration.rubi_4_1_1_1_r24"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.var "b")) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203864
  description := "RUBI 4.1.1.1 #24"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:24" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#24"

/-- The heads `rule31` uses, with their registered meanings. -/
noncomputable def rule31.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

/-- RUBI 4.1.1.1 #25 -/
def rule32 : CRule where
  id := "integration.rubi_4_1_1_1_r25"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "EllipticF"⟩ (.args [(.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "d") (.var "x")))), (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int (-1))))])))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "b"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 203865
  description := "RUBI 4.1.1.1 #25"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:25" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#25"

/-- The heads `rule32` uses, with their registered meanings. -/
noncomputable def rule32.heads : List OSR.HeadSem := [OSR.Heads.ellipticF]

end

end OSR.Rubi.S4_1_1_1
