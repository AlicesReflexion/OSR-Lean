module

public import OSR.HeadSemantics
public import OSR.Heads.Binomial
public import OSR.Heads.Sum
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.1.2 (d sec)^m (a+b tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi.S4_3_1_2

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.2 #11 -/
def rule11 : CRule where
  id := "integration.rubi_4_3_1_2_r11"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "n") (.int 1),
    .gt (.int 0) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204704
  description := "RUBI 4.3.1.2 #11"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:11" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#11"

/-- The heads `rule11` uses, with their registered meanings. -/
noncomputable def rule11.heads : List OSR.HeadSem := []

/-- RUBI 4.3.1.2 #15 -/
def rule15 : CRule where
  id := "integration.rubi_4_3_1_2_r15"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["d", "e", "f", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.var "n")),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.var "n")),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.var "n")),
    .or (.or (.or (.gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.var "n")),
    .or (.or (.or (.gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.gt (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.var "n")),
    .or (.or (.or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.var "n")),
    .or (.or (.or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.var "n")),
    .or (.or (.or (.gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)) (.eq (.var "n") (.int (-2)))) (.int (.app2 .add (.var "m") (.var "n")))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .or (.or (.or (.gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.var "n")),
    .or (.or (.or (.gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.or (.or (.gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)) (.eq (.var "n") (.int (-2)))) (.gt (.app2 .add (.var "m") (.var "n")) (.int 0))) (.gt (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 1)) (.int 0)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204708
  description := "RUBI 4.3.1.2 #15"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:15" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#15"

/-- Rubi 4.17.3.0 4.3.1.2 #27 -/
def rule27 : CRule where
  id := "integration.release4173_4_3_1_2_r27"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.var "I1") (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.app2 .mul (.pow (.var "a") (.var "n")) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.app2 .mul (.int 2) (.var "k"))])) (.pow (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "k")))) (.pow (.var "b") (.app2 .mul (.int 2) (.var "k")))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))]))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "n")) (.pow (.var "a") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "b") (.int 1))) (.bind ⟨"arith1", "sum"⟩ "k" (.args [(.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"combinat1", "binomial"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.int 2) (.var "k")) (.int 1))])) (.pow (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "k")))) (.pow (.var "b") (.app2 .mul (.int 2) (.var "k")))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int 2) (.var "k"))))]) (.args [(.int 0), (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))])))))]
  independent := ["e", "f", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 204718
  description := "Rubi 4.17.3.0 4.3.1.2 #27"
  provenance := release "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#27"

/-- The heads `rule27` uses, with their registered meanings. -/
noncomputable def rule27.heads : List OSR.HeadSem := [OSR.Heads.finiteSum, OSR.Heads.binomial]

end

end OSR.Rubi.S4_3_1_2
