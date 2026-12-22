module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_3_9

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.9 #27 -/
def rule9 : CRule where
  id := "integration.rubi_4_3_9_r27"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:27"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204906
  description := "RUBI 4.3.9 #27"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:27" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#27"

/-- The heads `rule9` uses, with their registered meanings. -/
noncomputable def rule9.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #28 -/
def rule10 : CRule where
  id := "integration.rubi_4_3_9_r28"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))) (.pow (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204907
  description := "RUBI 4.3.9 #28"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:28" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#28"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #29 -/
def rule13 : CRule where
  id := "integration.rubi_4_3_9_r29"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204910
  description := "RUBI 4.3.9 #29"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:29" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#29"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #30 -/
def rule14 : CRule where
  id := "integration.rubi_4_3_9_r30"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2))) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .mul (.var "a") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.var "n")))) (.var "p"))))]
  substs := [("I1", (.app2 .mul (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204911
  description := "RUBI 4.3.9 #30"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:30" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#30"

/-- The heads `rule14` uses, with their registered meanings. -/
noncomputable def rule14.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #31 -/
def rule25 : CRule where
  id := "integration.rubi_4_3_9_r31"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204922
  description := "RUBI 4.3.9 #31"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:31" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#31"

/-- The heads `rule25` uses, with their registered meanings. -/
noncomputable def rule25.heads : List OSR.HeadSem := []

/-- RUBI 4.3.9 #32 -/
def rule26 : CRule where
  id := "integration.rubi_4_3_9_r32"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.fn "g" (.args [(.var "d"), (.var "e")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")) (.var "p")))) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.var "n")))) (.app2 .mul (.var "a") (.pow (.app2 .mul (.fn "g" (.args [(.var "d"), (.var "e")])) (.var "x")) (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.fn "g" (.args [(.var "d"), (.var "e")])) (.int (-1)))))]
  independent := ["d", "e", "m", "a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.fn "g" (.args [(.var "d"), (.var "e")])) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 204923
  description := "RUBI 4.3.9 #32"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:32" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#32"

/-- The heads `rule26` uses, with their registered meanings. -/
noncomputable def rule26.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S4_3_9
