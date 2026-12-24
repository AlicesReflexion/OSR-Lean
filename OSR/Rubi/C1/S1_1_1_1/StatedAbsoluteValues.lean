module

public import OSR.HeadSemantics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.RecLin
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.Statements

@[expose] public section

/-!
# Rubi section 1.1.1.1: a locally constant factor, with absolute values

Over ℝ, a power of a factor V with an exponent that is not an integer has no value where V < 0.  With |V| for V the
results have a value wherever the integrands have one.
-/

namespace OSR.Rubi.S1_1_1_1

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.1.1.1 #29 with absolute values: |x| -/
def rule29_corrected : CRule where
  id := "integration.release4173_1_1_1_1_r29_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:29"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "m", "n", "p"]
  conditions := [.nint (.var "p")]
  priority := 200022
  description := "Rubi 4.17.3.0 1.1.1.1 #29, with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.1.1.1 #34 with absolute values: |a x| -/
def rule34_corrected : CRule where
  id := "integration.release4173_1_1_1_1_r34_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  independent := ["a", "b", "c", "d", "i", "j", "k", "m", "p", "q", "r", "u"]
  conditions := [.nint (.var "p"),
    .nint (.var "q"),
    .nint (.var "r")]
  priority := 28
  description := "Integrate the release rule as printed under its source conditions., with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.1.1.1 #35 with absolute values: |a x| -/
def rule35_corrected : CRule where
  id := "integration.release4173_1_1_1_1_r35_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:35"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q"))))))]
  independent := ["a", "b", "c", "i", "j", "m", "p", "q", "u"]
  conditions := [.nint (.var "p"),
    .nint (.var "q")]
  priority := 200028
  description := "Rubi 4.17.3.0 1.1.1.1 #35, with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#35", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.1.1.1 #36 with absolute values: |a x|, |b|, and |a| -/
def rule36_corrected : CRule where
  id := "integration.release4173_1_1_1_1_r36_corrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "b")) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.pow (.app1 .abs (.var "a")) (.app2 .mul (.var "i") (.fn "k" (.args [(.var "p")])))) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "i") (.fn "k" (.args [(.var "p")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p")))))]
  independent := ["a", "m", "b", "i", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "b") (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 200029
  description := "Rubi 4.17.3.0 1.1.1.1 #36, with absolute values"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#36"

/-- The heads of `rule36_corrected`. -/
noncomputable def rule36_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.1 #38 with absolute values: |x| -/
def rule38_corrected : CRule where
  id := "integration.release4173_1_1_1_1_r38_corrected"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:38"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.var "k") (.var "r")) (.app2 .mul (.var "m") (.var "p"))) (.app2 .mul (.var "n") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .add (.app2 .mul (.var "k") (.var "r")) (.app2 .mul (.var "m") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))))))]
  independent := ["a", "b", "c", "k", "m", "n", "p", "q", "r", "u"]
  conditions := [.nint (.var "p"),
    .nint (.var "q"),
    .nint (.var "r")]
  priority := 200031
  description := "Rubi 4.17.3.0 1.1.1.1 #38, with absolute values"
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#38", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- RUBI 1.1.1.1 #39 with absolute values: |x|, |a|, and |b| -/
def rule39_corrected : CRule where
  id := "integration.release4173_1_1_1_1_r39_corrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "p")]))) (.pow (.app1 .abs (.var "b")) (.fn "k1" (.args [(.var "q")])))) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.fn "k1" (.args [(.var "q")])))))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "k" (.args [(.var "p")])) (.var "m")))) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "k1" (.args [(.var "q")])) (.var "n"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))))))]
  independent := ["a", "m", "p", "b", "n", "q"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k1" (.args [(.var "q")])),
    .nint (.var "p"),
    .nint (.var "q"),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 200032
  description := "Rubi 4.17.3.0 1.1.1.1 #39, with absolute values"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#39"

/-- The heads of `rule39_corrected`. -/
noncomputable def rule39_corrected.heads : List OSR.HeadSem := []

/-- RUBI 1.1.1.1 #14 with absolute values: |x| and |a| -/
def rule40_corrected : CRule where
  id := "integration.rubi_9_1_r14_corrected"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .add (.app2 .mul (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "k" (.args [(.var "m")])) (.var "n"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "m") (.var "n")))))]
  independent := ["a", "n", "m"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .nint (.var "m"),
    .ne (.var "a") (.int 0)]
  priority := 200033
  description := "RUBI 9.1 #14, with absolute values"
  provenance := migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:14" "9 Miscellaneous/9.1 Integrand simplification rules.m#14"

/-- The heads of `rule40_corrected`. -/
noncomputable def rule40_corrected.heads : List OSR.HeadSem := []

end OSR.Rubi.S1_1_1_1
