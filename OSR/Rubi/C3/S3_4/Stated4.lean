module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.PolyLog
public import OSR.Heads.Polynomial
public import OSR.Heads.Rational
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 3.4 u (a+b log(c (d+e x^m)^n))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S3_4

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 3.4 #30 -/
def rule1 : CRule where
  id := "integration.rubi_3_4_r30"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:30"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.fn "Pq" (.args [(.var "x")])) (.var "m")) (.app1 .ln (.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))))
  result := (.app2 .mul (.fn "k" (.args [(.var "m")])) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))))])))
  independent := ["m"]
  conditions := [.int (.var "m"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "p" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .mul (.pow (.fn "Pq" (.args [(.var "x")])) (.var "m")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))))), (.app2 .mul (.fn "k" (.args [(.var "m")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")])))]) (.args []),
    .ne (.var "m") (.int 0)]
  priority := 203680
  description := "RUBI 3.4 #30"
  provenance := migratedList "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:30" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#30"

/-- The heads `rule1` uses, with their registered meanings. -/
noncomputable def rule1.heads : List OSR.HeadSem := [OSR.Heads.polyQ, OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.agree]

/-- RUBI 3.4 #33 -/
def rule22 : CRule where
  id := "integration.rubi_3_4_r33"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:33"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])))) (.pow (.var "h") (.int (-1))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "h") (.var "n")) (.int (-1))))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "h") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["h", "m", "f", "g", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "m"),
    .nint (.var "m"),
    .int (.var "n"),
    .int (.var "r"),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203700
  description := "RUBI 3.4 #33"
  provenance := migratedList "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:33" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#33"

/-- The heads `rule22` uses, with their registered meanings. -/
noncomputable def rule22.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- RUBI 3.4 #38 -/
def rule34 : CRule where
  id := "integration.rubi_3_4_r38"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "h") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "s")))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.pow (.var "h") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.app2 .mul (.var "g") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "s")))) (.pow (.pow (.var "h") (.var "s")) (.int (-1))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.pow (.pow (.var "h") (.var "n")) (.int (-1))))) (.var "p")))))) (.var "q"))))]
  substs := [("I1", (.pow (.app2 .mul (.var "h") (.var "x")) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.int (-1))))))]
  independent := ["h", "m", "f", "g", "s", "r", "a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.rat (.var "m"),
    .nint (.var "m"),
    .int (.var "n"),
    .int (.var "s"),
    .ne (.var "h") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "s") (.int 0),
    .ne (.var "r") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0)]
  priority := 203711
  description := "RUBI 3.4 #38"
  provenance := migratedList "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:38" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#38"

/-- The heads `rule34` uses, with their registered meanings. -/
noncomputable def rule34.heads : List OSR.HeadSem := [OSR.Heads.denominator]

/-- Rubi 4.17.3.0 3.4 #38 -/
def rule38 : CRule where
  id := "integration.release4173_3_4_r38"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m:38"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.fn "F" (.args [(.app2 .mul (.var "f") (.var "x"))])) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.pow (.fn "F" (.args [(.app2 .mul (.var "f") (.var "x"))])) (.var "m"))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 203715
  description := "Rubi 4.17.3.0 3.4 #38"
  provenance := release "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#38"

/-- The heads `rule38` uses, with their registered meanings. -/
noncomputable def rule38.heads : List OSR.HeadSem := []

/-- RUBI 3.4 #39 -/
def listRule39 : CRule where
  id := "integration.rubi_3_4_r39"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:39"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.fn "F" (.args [(.app2 .mul (.var "f") (.var "x"))])) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.pow (.fn "F" (.args [(.app2 .mul (.var "f") (.var "x"))])) (.var "m"))),
    ("I2", (.app2 .mul (.app2 .mul (.var "I1") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "a", "b", "c", "d", "e", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))]
  priority := 203718
  description := "RUBI 3.4 #39"
  provenance := migratedList "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:39" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#39"

/-- The heads `listRule39` uses, with their registered meanings. -/
noncomputable def listRule39.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S3_4
