module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S5_3_6

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rule42 : CRule where
  id := "integration.release4173_5_3_6_r42"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:42"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))) (.int (-1))))))))]
  conditions := [.ne (.var "u") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "n", "u"]
  priority := 5712
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#42", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule78 : CRule where
  id := "integration.release4173_5_3_6_r78"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:78"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.var "u") (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "c") (.int (-1))))))))))]
  conditions := []
  independent := ["a", "b", "c", "n", "u"]
  priority := 5748
  description := "Normalize the reciprocal argument of the inverse function inside a residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#78", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus

def rule7 : CRule where
  id := "integration.release4173_5_3_6_r7"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.var "x") (.var "p")) (.int (-1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p"),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 5679
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rule32 : CRule where
  id := "integration.release4173_5_3_6_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int (2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "d") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.var "x") (.app2 .mul (.int (2)) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "x") (.int (2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.var "d"))) (.int (0)), .int (.var "p")]
  independent := ["a", "c", "d", "n", "p", "u"]
  priority := 5703
  description := "Factor a reciprocal power under an inverse-angle exponential."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.6 #13 -/
def rule13 : CRule where
  id := "integration.rubi_5_3_6_r13"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "a") (.var "x")) (.int 2)))]
  priority := 12023
  description := "RUBI 5.3.6 #13"
  provenance := Toolkit.Statements.Helpers.integrationRec168_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#13"

/-- The heads `rule13` uses, with their registered meanings. -/
noncomputable def rule13.heads : List OSR.HeadSem := []

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 5.3.6 #55 -/
def rule57 : CRule where
  id := "integration.rubi_5_3_6_r55"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15606
  description := "RUBI 5.3.6 #55"
  provenance := Toolkit.Statements.Helpers.integrationRec184_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:55" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#55"

/-- The heads `rule57` uses, with their registered meanings. -/
noncomputable def rule57.heads : List OSR.HeadSem := []

/-- RUBI 5.3.6 #60 -/
def rule62 : CRule where
  id := "integration.rubi_5_3_6_r60"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.var "a")) (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 3)) (.var "c")) (.pow (.var "n") (.int 2))) (.app2 .add (.pow (.var "n") (.int 2)) (.int 1))) (.int (-1))))
  independent := ["a", "c", "d", "n", "p"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .eq (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .ne (.app2 .add (.pow (.var "n") (.int 2)) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 15612
  description := "RUBI 5.3.6 #60"
  provenance := Toolkit.Statements.Helpers.integrationRec184_migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#60"

/-- The heads `rule62` uses, with their registered meanings. -/
noncomputable def rule62.heads : List OSR.HeadSem := []

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 5.3.6 #10 -/
def rule10 : CRule where
  id := "integration.rubi_5_3_6_r10"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.var "x") (.var "p")) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["c", "d", "p", "n", "a"]
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [(.var "x"), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))]
  priority := 206375
  description := "RUBI 5.3.6 #10"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#10"

/-- The heads `rule10` uses, with their registered meanings. -/
noncomputable def rule10.heads : List OSR.HeadSem := []

/-- RUBI 5.3.6 #39 -/
def rule41 : CRule where
  id := "integration.rubi_5_3_6_r39"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  independent := ["u", "c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.int 1) (.pow (.var "a") (.int 2))))) (.int 0),
    .nint (.var "p"),
    .ge (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.pow (.var "a") (.int 2))) (.int (-1)))),
    .ne (.var "u") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206404
  description := "RUBI 5.3.6 #39"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:39" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#39"

/-- RUBI 5.3.6 #62 -/
def rule64 : CRule where
  id := "integration.rubi_5_3_6_r62"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:62"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "p"))) (.pow (.pow (.var "a") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.var "x"))) (.pow (.app1 .cot (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))))) (.pow (.pow (.app1 .cos (.var "x")) (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1)))) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))]
  independent := ["m", "c", "d", "p", "n", "a"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .int (.var "m"),
    .int (.var "p"),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206427
  description := "RUBI 5.3.6 #62"
  provenance := migrated "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:62" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#62"

/-- The heads `rule64` uses, with their registered meanings. -/
noncomputable def rule64.heads : List OSR.HeadSem := []

end

end OSR.Rubi.S5_3_6
