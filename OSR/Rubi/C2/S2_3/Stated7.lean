module

public import OSR.HeadSemantics
public import OSR.Heads.Derivative
public import OSR.Heads.IncompleteGamma
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 2.3 Miscellaneous exponentials: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S2_3

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #92 -/
def rule22 : CRule where
  id := "integration.rubi_2_3_r92"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "n")])) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "k" (.args [(.var "n")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.fn "k" (.args [(.var "n")])) (.var "n"))))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "n")])) (.int (-1))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .gt (.int 5) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .nint (.var "n"),
    .ne (.fn "k" (.args [(.var "n")])) (.int 0),
    .or (.nrat (.var "n")) (.eq (.fn "k" (.args [(.var "n")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203332
  description := "RUBI 2.3 #92"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:92" "2 Exponentials/2.3 Miscellaneous exponentials.m#92"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 2.3 #93 -/
def rule24 : CRule where
  id := "integration.rubi_2_3_r93"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:93"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.var "a"))) (.pow (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))])))
  independent := ["e", "f", "m", "F", "a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203334
  description := "RUBI 2.3 #93"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:93" "2 Exponentials/2.3 Miscellaneous exponentials.m#93"

/-- The heads `rule24` uses, with their registered meanings. -/
noncomputable def rule24.heads : List OSR.HeadSem := [OSR.Heads.incompleteGamma]

/-- RUBI 2.3 #93 for `m ∈ ℤ` or `f/d > 0`. -/
def rule24_nondegenerate : CRule where
  id := "integration.rubi_2_3_r93_nondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:93"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "F") (.var "a"))) (.pow (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.head ⟨"rubi1", "Gamma"⟩ (.args [(.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F")))])))
  independent := ["e", "f", "m", "F", "a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.int 0))]
  priority := 203334
  description := "RUBI 2.3 #93"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:93" "2 Exponentials/2.3 Miscellaneous exponentials.m#93"

/-- The heads `rule24_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule24_nondegenerate.heads : List OSR.HeadSem := rule24.heads

/-- RUBI 2.3 #95 -/
def rule55 : CRule where
  id := "integration.rubi_2_3_r95"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.pow (.var "G") (.app2 .add (.app2 .mul (.var "f") (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.var "h")) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")]))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.ge (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))) (.ge (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1)))) (.int 1)),
    .ne (.fn "s" (.args [(.var "g"), (.var "h"), (.var "G"), (.var "d"), (.var "e"), (.var "F")])) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203365
  description := "RUBI 2.3 #95"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95" "2 Exponentials/2.3 Miscellaneous exponentials.m#95"

/-- The heads `rule55` uses, with their registered meanings. -/
noncomputable def rule55.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #96 -/
def rule56 : CRule where
  id := "integration.rubi_2_3_r96"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:96"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.var "f")) (.pow (.var "g") (.int (-1))))))) (.pow (.var "x") (.app2 .mul (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "G") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.int (-1))))))]
  independent := ["G", "h", "f", "g", "a", "b", "F", "e", "c", "d", "p"]
  conditions := [.or (.gt (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1))))) (.gt (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G"))) (.int (-1)))) (.int 1)),
    .ne (.fn "s" (.args [(.var "d"), (.var "e"), (.var "F"), (.var "g"), (.var "h"), (.var "G")])) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "G") (.int 1),
    .ne (.var "F") (.int 1)]
  priority := 203366
  description := "RUBI 2.3 #96"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:96" "2 Exponentials/2.3 Miscellaneous exponentials.m#96"

/-- The heads `rule56` uses, with their registered meanings. -/
noncomputable def rule56.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #97 -/
def rule63 : CRule where
  id := "integration.rubi_2_3_r97"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:97"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "q")))))]
  independent := ["e", "f", "m", "a", "b", "F", "u0", "u1", "p", "c", "d", "v0", "v1", "q"]
  conditions := [.int (.var "p"),
    .int (.var "q"),
    .ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203371
  description := "RUBI 2.3 #97"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:97" "2 Exponentials/2.3 Miscellaneous exponentials.m#97"

/-- The heads `rule63` uses, with their registered meanings. -/
noncomputable def rule63.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #103 -/
def rule100 : CRule where
  id := "integration.rubi_2_3_r103"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:103"
  shape := .antiderivSubst; x := "x"
  body := (.fn "f" (.args [(.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "f" (.args [(.var "x")])) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  independent := ["F", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "F") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203407
  description := "RUBI 2.3 #103"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:103" "2 Exponentials/2.3 Miscellaneous exponentials.m#103"

/-- The heads `rule100` uses, with their registered meanings. -/
noncomputable def rule100.heads : List OSR.HeadSem := []

/-- RUBI 2.3 #105 -/
def rule106 : CRule where
  id := "integration.rubi_2_3_r105"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:105"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.app2 .add (.fn "v" (.args [(.var "x")])) (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.fn "v" (.args [(.var "x")])) (.fn "y" (.args [(.var "x")]))) (.pow (.app2 .mul (.app1 .ln (.var "F")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int (-1))))]) (.args [(.var "x")])) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1)))))) (.fn "y" (.args [(.var "x")])))
  result := (.app2 .mul (.pow (.var "F") (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.fn "v" (.args [(.var "x")])) (.fn "y" (.args [(.var "x")]))) (.pow (.app2 .mul (.app1 .ln (.var "F")) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int (-1)))))
  independent := ["F"]
  conditions := [.ne (.var "F") (.int 1)]
  priority := 203413
  description := "RUBI 2.3 #105"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:105" "2 Exponentials/2.3 Miscellaneous exponentials.m#105"

/-- The heads `rule106` uses, with their registered meanings. -/
noncomputable def rule106.heads : List OSR.HeadSem := [OSR.Heads.derivative]

/-- RUBI 2.3 #4 -/
def listRule4 : CRule where
  id := "integration.rubi_2_3_r4"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "m"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "m"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))]
  independent := ["m", "F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203422
  description := "RUBI 2.3 #4"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:4" "2 Exponentials/2.3 Miscellaneous exponentials.m#4"

/-- The heads `listRule4` uses, with their registered meanings. -/
noncomputable def listRule4.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #5 -/
def listRule5 : CRule where
  id := "integration.rubi_2_3_r5"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "m"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.fn "u" (.args [(.var "x")])) (.var "m")))))]
  independent := ["m", "F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .int (.var "m"),
    .ne (.var "v1") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203423
  description := "RUBI 2.3 #5"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:5" "2 Exponentials/2.3 Miscellaneous exponentials.m#5"

/-- The heads `listRule5` uses, with their registered meanings. -/
noncomputable def listRule5.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #30 -/
def listRule30 : CRule where
  id := "integration.rubi_2_3_r30"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")]))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "v" (.args [(.var "x")])))))))]
  independent := ["F", "a", "b"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203427
  description := "RUBI 2.3 #30"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:30" "2 Exponentials/2.3 Miscellaneous exponentials.m#30"

/-- The heads `listRule30` uses, with their registered meanings. -/
noncomputable def listRule30.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

/-- RUBI 2.3 #107 -/
def listRule107 : CRule where
  id := "integration.rubi_2_3_r107"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m")))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))]
  independent := ["d", "e", "k", "m", "F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "v1") (.int 0),
    .nint (.var "m")]
  offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]
  priority := 203431
  description := "RUBI 2.3 #107"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107" "2 Exponentials/2.3 Miscellaneous exponentials.m#107"

/-- The heads `listRule107` uses, with their registered meanings. -/
noncomputable def listRule107.heads : List OSR.HeadSem := [OSR.Heads.polyQ]

end

end OSR.Rubi.S2_3
