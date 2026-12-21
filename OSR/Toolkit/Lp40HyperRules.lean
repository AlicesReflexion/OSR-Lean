module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Rubi.C7.S7_3_6.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp40HyperRules

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus

abbrev lp40HyperRules_tanh := Expr.app1 .tanh

abbrev lp40HyperRules_coth := Expr.app1 .coth

abbrev lp40HyperRules_ln := Expr.app1 .ln

def integerExponentFinding := "independence: Rubi IGtQ[p,1] and ILtQ[n,0] test evaluated integers. Both matched integer values are independent of x."

/-- Rubi 6.7.8, release cell 31. -/
def logTanh : CRule where
  id := "integration.release4173_6_7_8_r31"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:31"
  x := "x"
  shape := .antiderivRec
  body := (Statements.lp40HyperRules_pow (lp40HyperRules_tanh (Statements.lp40HyperRules_mul (.var "d") (Statements.lp40HyperRules_add (.var "a") (Statements.lp40HyperRules_mul (.var "b") (lp40HyperRules_ln (.var "x")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (-1)) (Statements.lp40HyperRules_mul (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d"))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (1)) (Statements.lp40HyperRules_mul (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d"))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "p"]
  conditions := []
  priority := 6158
  description := "Rubi 6.7.8 cell 31 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Statements.lp40HyperRules_revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#31", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 32. -/
def logCoth : CRule where
  id := "integration.release4173_6_7_8_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:32"
  x := "x"
  shape := .antiderivRec
  body := (Statements.lp40HyperRules_pow (lp40HyperRules_coth (Statements.lp40HyperRules_mul (.var "d") (Statements.lp40HyperRules_add (.var "a") (Statements.lp40HyperRules_mul (.var "b") (lp40HyperRules_ln (.var "x")))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",(Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (-1)) (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (-1)) (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d")))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (1)) (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (-1)) (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d")))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "p"]
  conditions := []
  priority := 6159
  description := "Rubi 6.7.8 cell 32 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Statements.lp40HyperRules_revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#32", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 35. -/
def weightedLogTanh : CRule where
  id := "integration.release4173_6_7_8_r35"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:35"
  x := "x"
  shape := .antiderivRec
  body := (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_mul (.var "e") (.var "x")) (.var "m")) (Statements.lp40HyperRules_pow (lp40HyperRules_tanh (Statements.lp40HyperRules_mul (.var "d") (Statements.lp40HyperRules_add (.var "a") (Statements.lp40HyperRules_mul (.var "b") (lp40HyperRules_ln (.var "x")))))) (.var "p")))
  result := .var "I1"
  integrals := [("I1",(Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_mul (.var "e") (.var "x")) (.var "m")) (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (-1)) (Statements.lp40HyperRules_mul (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d"))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p"))) (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (1)) (Statements.lp40HyperRules_mul (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d"))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "m", "p"]
  conditions := []
  priority := 6162
  description := "Rubi 6.7.8 cell 35 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Statements.lp40HyperRules_revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#35", license := some "MIT"}]}

/-- Rubi 6.7.8, release cell 36. -/
def weightedLogCoth : CRule where
  id := "integration.release4173_6_7_8_r36"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m:36"
  x := "x"
  shape := .antiderivRec
  body := (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_mul (.var "e") (.var "x")) (.var "m")) (Statements.lp40HyperRules_pow (lp40HyperRules_coth (Statements.lp40HyperRules_mul (.var "d") (Statements.lp40HyperRules_add (.var "a") (Statements.lp40HyperRules_mul (.var "b") (lp40HyperRules_ln (.var "x")))))) (.var "p")))
  result := .var "I1"
  integrals := [("I1",(Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_mul (.var "e") (.var "x")) (.var "m")) (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (-1)) (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (-1)) (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d")))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p"))) (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_pow (Statements.lp40HyperRules_add (.int (1)) (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (-1)) (Statements.exp (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "a")) (.var "d")))) (Statements.lp40HyperRules_pow (.var "x") (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int (2)) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "m", "p"]
  conditions := []
  priority := 6163
  description := "Rubi 6.7.8 cell 36 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Statements.lp40HyperRules_revision, locator := "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#36", license := some "MIT"}]}

def halfIntegerGuard : Cond := .int (Statements.lp40HyperRules_mul (.var "n") (Statements.lp40HyperRules_pow (.int 2) (.int (-1))))

def scaleIntegerGuard : Cond := .int (Statements.lp40HyperRules_mul (Statements.lp40HyperRules_mul (.int 2) (.var "b")) (.var "d"))

def lp40HyperRules_corrected (r:CRule) (g:Cond) : CRule := {r with id:=r.id++"_nondegenerate", conditions:=r.conditions++[g]}

def logTanhInteger := lp40HyperRules_corrected logTanh scaleIntegerGuard

def logCothInteger := lp40HyperRules_corrected logCoth scaleIntegerGuard

def weightedLogTanhInteger := lp40HyperRules_corrected weightedLogTanh scaleIntegerGuard

def weightedLogCothInteger := lp40HyperRules_corrected weightedLogCoth scaleIntegerGuard

def affineArtanhExpInteger := lp40HyperRules_corrected Rubi.S7_3_6.rule41 halfIntegerGuard

def weightedAffineArtanhExpInteger := lp40HyperRules_corrected Rubi.S7_3_6.rule43 halfIntegerGuard

end

end OSR.Toolkit
