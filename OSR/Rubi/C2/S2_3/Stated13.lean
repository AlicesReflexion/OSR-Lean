module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 2.3: a locally constant factor in front of an integral of powers of `y = F ^ (e (c + d x) / s)`

Over ℂ, `G ^ (h (f + g x))` and the matching power of `y` differ by a factor that jumps where `y` crosses the
negative real axis and is constant elsewhere. RUBI writes the value of this factor near one point. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #95 with a locally constant factor, for every quotient of the logarithms. -/
def rule55_corrected : CRule where
  id := "integration.rubi_2_3_r95_corrected"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")]))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.ne (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "F") (.int 1),
    .int (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")]))]
  offCutComplex := [(.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int (-1)))))]
  priority := 203365
  description := "RUBI 2.3 #95"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95" "2 Exponentials/2.3 Miscellaneous exponentials.m#95"

/-- The heads `rule55_corrected` uses, with their registered meanings. -/
noncomputable def rule55_corrected.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S2_3
