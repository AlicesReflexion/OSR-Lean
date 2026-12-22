module

public import OSR.HeadSemantics
public import OSR.Heads.ImaginaryUnit
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.1.7 (d trig)^m (a+b (c sin)^n)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_1_7

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 4.1.7 #44 -/
def rule44 : CRule where
  id := "integration.release4173_4_1_7_r44"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 4) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1)))]) (.args [(.int 1), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "e", "f", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204416
  description := "Rubi 4.17.3.0 4.1.7 #44"
  provenance := release "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#44"

/-- The heads `rule44` uses, with their registered meanings. -/
noncomputable def rule44.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

/-- RUBI 4.1.7 #18 -/
def listRule18 : CRule where
  id := "integration.rubi_4_1_7_r18"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.const .pi)) (.app2 .mul (.app2 .mul (.int 4) (.var "k")) (.pow (.var "n") (.int (-1)))))) (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")]))) (.int (-1))))) (.int (-1)))]) (.args [(.int 1), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))])))]
  independent := ["a", "b", "e", "f", "n"]
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.var "n") (.int 0),
    .eq (.pow (.fn "r" (.args [(.var "a"), (.var "b"), (.var "n")])) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204447
  description := "RUBI 4.1.7 #18"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:18" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#18"

/-- The heads `listRule18` uses, with their registered meanings. -/
noncomputable def listRule18.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit, OSR.Heads.finiteSum]

end

end OSR.Rubi.S4_1_7
