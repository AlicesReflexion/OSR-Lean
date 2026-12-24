module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.IncompleteGamma
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 2.3: substitutions by a root or an exponential function, over ℂ

Over ℂ the new variable `y` is a root or an exponential function, and `y ^ p` is the expected power of the
old one only if the index of the root is at least 1 in size or the exponent `p` is an integer. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #92, where the index of the root is at least 1 or at most -1. -/
def rule22_nondegenerate : CRule where
  id := "integration.rubi_2_3_r92_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "n")])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.fn "k" (.args [(.var "n")])) (.var "n"))))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "n")])) (.int (-1))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.ne (.fn "k" (.args [(.var "n")])) (.int 0),
    .or (.nrat (.var "n")) (.eq (.fn "k" (.args [(.var "n")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))),
    .ne (.var "d") (.int 0),
    .or (.ge (.fn "k" (.args [(.var "n")])) (.int 1)) (.ge (.int (-1)) (.fn "k" (.args [(.var "n")])))]
  priority := 203332
  description := "RUBI 2.3 #92"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92" "2 Exponentials/2.3 Miscellaneous exponentials.m#92"

/-- The heads `rule22_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule22_nondegenerate.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 2.3 #95, where the exponents of the new variable are integers. -/
def rule55_nondegenerate : CRule where
  id := "integration.rubi_2_3_r95_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.pow (.var "G") (.app2 .add (.app2 .mul (.var "f") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.var "h")) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")]))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.ne (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "F") (.int 1),
    .int (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])),
    .int (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))))]
  priority := 203365
  description := "RUBI 2.3 #95"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95" "2 Exponentials/2.3 Miscellaneous exponentials.m#95"

/-- The heads `rule55_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule55_nondegenerate.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #96, where the exponents of the new variable are integers. -/
def rule56_nondegenerate : CRule where
  id := "integration.rubi_2_3_r96_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:96"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.var "f")) (.pow (.var "g") (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "G") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.ne (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "G") (.int 1),
    .int (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])),
    .int (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))))]
  priority := 203366
  description := "RUBI 2.3 #96"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:96" "2 Exponentials/2.3 Miscellaneous exponentials.m#96"

/-- The heads `rule56_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule56_nondegenerate.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S2_3
