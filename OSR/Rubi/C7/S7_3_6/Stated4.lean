module

public import OSR.HeadSemantics
public import OSR.Calculus
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 7.3.6: the rules 42 and 84, with the substitution `y = ((1 + w)/(1 - w))^(n/2)` -/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.Toolkit

def rule42_exponential : CRule where
  id := "integration.rubi_7_3_3_exp_r40"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19376
  description := "RUBI 7.3.3 #40"
  provenance := Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#40"

/-- The heads `rule42_exponential` uses. -/
noncomputable def rule42_exponential.heads : List OSR.HeadSem := []

def rule42 : CRule where
  id := "integration.rubi_7_3_6_r40"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19699
  description := "RUBI 7.3.6 #40"
  provenance := Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#40"

/-- The heads `rule42` uses. -/
noncomputable def rule42.heads : List OSR.HeadSem := []

/-- `rule42` for every `n ≠ 0`, over ℝ. -/
def rule42_every_exponent : CRule := {rule42 with
  id := rule42.id ++ "_every_exponent"
  conditions := [.int (.var "m"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]}

/-- The heads `rule42_every_exponent` uses. -/
noncomputable def rule42_every_exponent.heads : List OSR.HeadSem := []

def rule84_exponential : CRule where
  id := "integration.rubi_7_3_3_exp_r78"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:78"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19377
  description := "RUBI 7.3.3 #78"
  provenance := Statements.Helpers.integrationRec195_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:78" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#78"

/-- The heads `rule84_exponential` uses. -/
noncomputable def rule84_exponential.heads : List OSR.HeadSem := []

def rule84 : CRule where
  id := "integration.rubi_7_3_6_r78"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:78"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19700
  description := "RUBI 7.3.6 #78"
  provenance := Statements.Helpers.integrationRec196_migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:78" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#78"

/-- The heads `rule84` uses. -/
noncomputable def rule84.heads : List OSR.HeadSem := []

/-- `rule84` for every `n ≠ 0`, over ℝ. -/
def rule84_every_exponent : CRule := {rule84 with
  id := rule84.id ++ "_every_exponent"
  conditions := [.int (.var "m"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]}

/-- The heads `rule84_every_exponent` uses. -/
noncomputable def rule84_every_exponent.heads : List OSR.HeadSem := []

end OSR.Rubi.S7_3_6
