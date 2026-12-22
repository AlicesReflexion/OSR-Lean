module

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
public import OSR.Export
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.RecLin
public import OSR.Toolkit.TrinomialSupport
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! Expression abbreviations and source records used in rule statements. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit.Statements

section
open Filter Topology
open OSR OSR.Calculus

abbrev Helpers.integrationAcosh_x : Expr := .var "x"

abbrev Helpers.integrationAcosh_v (s : String) : Expr := .var s

abbrev Helpers.integrationAcosh_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationAcosh_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationAcosh_inv (a : Expr) : Expr := .pow a (.int (-1))

abbrev Helpers.integrationAcosh_sqrt (a : Expr) : Expr := .app2 .root a (.int 2)

end

section
open OSR OSR.Calculus Filter Topology

abbrev Helpers.integrationAtanh_x : Expr := .var "x"

abbrev Helpers.integrationAtanh_v (s : String) : Expr := .var s

abbrev Helpers.integrationAtanh_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationAtanh_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationAtanh_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationAtanh_inv (a : Expr) : Expr := Helpers.integrationAtanh_pow a (.int (-1))

abbrev Helpers.integrationAtanh_sq (a : Expr) : Expr := Helpers.integrationAtanh_pow a (.int 2)

abbrev Helpers.integrationAtanh_sqrt (a : Expr) : Expr := .app2 .root a (.int 2)

abbrev Helpers.integrationAtanh_rad : Expr := Helpers.integrationAtanh_sqrt (Helpers.integrationAtanh_add (Helpers.integrationAtanh_v "a") (Helpers.integrationAtanh_mul (Helpers.integrationAtanh_v "b") (Helpers.integrationAtanh_sq Helpers.integrationAtanh_x)))

abbrev Helpers.integrationAtanh_arg : Expr := Helpers.integrationAtanh_mul (Helpers.integrationAtanh_mul (Helpers.integrationAtanh_v "c") Helpers.integrationAtanh_x) (Helpers.integrationAtanh_inv Helpers.integrationAtanh_rad)

abbrev Helpers.atanh : Expr := .app1 .arctanh Helpers.integrationAtanh_arg

abbrev Helpers.integrationCandidate_x : Expr := .var "x"

abbrev Helpers.integrationCandidate_v (s : String) : Expr := .var s

abbrev Helpers.integrationCandidate_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationCandidate_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationCandidate_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationCandidate_inv (a : Expr) : Expr := Helpers.integrationCandidate_pow a (.int (-1))

abbrev Helpers.integrationCandidate_sq (a : Expr) : Expr := Helpers.integrationCandidate_pow a (.int 2)

abbrev Helpers.integrationCandidate_sqrt (a : Expr) : Expr := .app2 .root a (.int 2)

abbrev Helpers.integrationCandidate_rad : Expr := Helpers.integrationCandidate_sqrt (Helpers.integrationCandidate_add (Helpers.integrationCandidate_v "a") (Helpers.integrationCandidate_mul (Helpers.integrationCandidate_v "b") (Helpers.integrationCandidate_sq Helpers.integrationCandidate_x)))

abbrev Helpers.integrationCandidate_arg : Expr := Helpers.integrationCandidate_mul (Helpers.integrationCandidate_mul (Helpers.integrationCandidate_v "c") Helpers.integrationCandidate_x) (Helpers.integrationCandidate_inv Helpers.integrationCandidate_rad)

abbrev Helpers.atan : Expr := .app1 .arctan Helpers.integrationCandidate_arg

abbrev Helpers.integrationExpPower_v (s : String) : Expr := .var s

abbrev Helpers.integrationExpPower_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationExpPower_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationExpPower_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationExpPower_inv (a : Expr) : Expr := Helpers.integrationExpPower_pow a (.int (-1))

abbrev Helpers.body : Expr := Helpers.integrationExpPower_pow (Helpers.integrationExpPower_pow (Helpers.integrationExpPower_v "F") (Helpers.integrationExpPower_mul (Helpers.integrationExpPower_v "c")
  (Helpers.integrationExpPower_add (Helpers.integrationExpPower_v "a") (Helpers.integrationExpPower_mul (Helpers.integrationExpPower_v "b") (Helpers.integrationExpPower_v "x"))))) (Helpers.integrationExpPower_v "n")

abbrev Helpers.integrationRec_x : Expr := .var "x"

abbrev Helpers.integrationRec_v (n : String) : Expr := .var n

abbrev Helpers.integrationRec_ln (e : Expr) : Expr := .app1 .ln e

abbrev Helpers.sin (e : Expr) : Expr := .app1 .sin e

abbrev Helpers.cos (e : Expr) : Expr := .app1 .cos e

abbrev Helpers.integrationRec_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationRec_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationRec_inv (e : Expr) : Expr := .pow e (.int (-1))

abbrev Helpers.integrationRec_sq (e : Expr) : Expr := .pow e (.int 2)

abbrev Helpers.neg (e : Expr) : Expr := Helpers.integrationRec_mul (.int (-1)) e

def Helpers.integrationRec_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec_repo, locator := legacy, revision := some Helpers.integrationRec_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- `log(d x^n)`. -/
abbrev Helpers.integrationRec_logDxn : Expr := Helpers.integrationRec_ln (Helpers.integrationRec_mul (Helpers.integrationRec_v "d") (.pow Helpers.integrationRec_x (Helpers.integrationRec_v "n")))

/-- `a x log(b x)`. -/
abbrev Helpers.xLog : Expr := Helpers.integrationRec_mul (Helpers.integrationRec_mul (Helpers.integrationRec_v "a") Helpers.integrationRec_x) (Helpers.integrationRec_ln (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") Helpers.integrationRec_x))

/-- `b c - a d`. -/
abbrev Helpers.detBC : Expr := Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") (Helpers.integrationRec_v "c")) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (Helpers.integrationRec_v "a")) (Helpers.integrationRec_v "d"))

/-- `a + b x^n`, `c + d x^n`. -/
abbrev Helpers.binA : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "a") (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") (.pow Helpers.integrationRec_x (Helpers.integrationRec_v "n")))

abbrev Helpers.binB : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "c") (Helpers.integrationRec_mul (Helpers.integrationRec_v "d") (.pow Helpers.integrationRec_x (Helpers.integrationRec_v "n")))

/-- `a + c x^2`, `d + f x^2`. -/
abbrev Helpers.quadA : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "a") (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq Helpers.integrationRec_x))

/-- `a + b x + c x^2`. -/
abbrev Helpers.trinom : Expr := Helpers.integrationRec_add (Helpers.integrationRec_add (Helpers.integrationRec_v "a") (Helpers.integrationRec_mul (Helpers.integrationRec_v "b") Helpers.integrationRec_x)) (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq Helpers.integrationRec_x))

/-- `2 c d - b e`. -/
abbrev Helpers.detCD : Expr := Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int 2) (Helpers.integrationRec_v "c")) (Helpers.integrationRec_v "d")) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (Helpers.integrationRec_v "b")) (Helpers.integrationRec_v "e"))

/-- `c d^2 + a e^2`. -/
abbrev Helpers.detQ : Expr := Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq (Helpers.integrationRec_v "d"))) (Helpers.integrationRec_mul (Helpers.integrationRec_v "a") (Helpers.integrationRec_sq (Helpers.integrationRec_v "e")))

/-- `c d^2 - b d e + a e^2`. -/
abbrev Helpers.detT : Expr :=
  Helpers.integrationRec_add (Helpers.integrationRec_add (Helpers.integrationRec_mul (Helpers.integrationRec_v "c") (Helpers.integrationRec_sq (Helpers.integrationRec_v "d"))) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (Helpers.integrationRec_v "b")) (Helpers.integrationRec_v "d")) (Helpers.integrationRec_v "e")))
    (Helpers.integrationRec_mul (Helpers.integrationRec_v "a") (Helpers.integrationRec_sq (Helpers.integrationRec_v "e")))

/-- `(e x)^m`. -/
abbrev Helpers.exm : Expr := .pow (Helpers.integrationRec_mul (Helpers.integrationRec_v "e") Helpers.integrationRec_x) (Helpers.integrationRec_v "m")

/-- `c + d x`. -/
abbrev Helpers.linCD : Expr := Helpers.integrationRec_add (Helpers.integrationRec_v "c") (Helpers.integrationRec_mul (Helpers.integrationRec_v "d") Helpers.integrationRec_x)

/-- `(c + d x)^n (e + f x)^p`. -/
abbrev Helpers.twoPow : Expr :=
  Helpers.integrationRec_mul (.pow Helpers.linCD (Helpers.integrationRec_v "n")) (.pow (Helpers.integrationRec_add (Helpers.integrationRec_v "e") (Helpers.integrationRec_mul (Helpers.integrationRec_v "f") Helpers.integrationRec_x)) (Helpers.integrationRec_v "p"))

/-- `b^2 - 4 a c`, `(b^2 - 4 a c)/(4 c)`, `(b + 2 c x)^2/(4 c)`. -/
abbrev Helpers.discr : Expr := Helpers.integrationRec_add (Helpers.integrationRec_sq (Helpers.integrationRec_v "b")) (Helpers.integrationRec_mul (Helpers.integrationRec_mul (Helpers.integrationRec_mul (.int (-1)) (.int 4)) (Helpers.integrationRec_v "a")) (Helpers.integrationRec_v "c"))

def Helpers.integrationRec10_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec10_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec10_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec10_repo, locator := legacy, revision := some Helpers.integrationRec10_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec11_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec11_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec11_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec11_repo, locator := legacy, revision := some Helpers.integrationRec11_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec12_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec12_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec13_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec13_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec13_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec13_repo, locator := legacy, revision := some Helpers.integrationRec13_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec14_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec14_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec14_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec14_repo, locator := legacy, revision := some Helpers.integrationRec14_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec15_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec15_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec15_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec15_repo, locator := legacy, revision := some Helpers.integrationRec15_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec16_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec16_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec17_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec17_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec18_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec18_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec18_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec18_repo, locator := legacy, revision := some Helpers.integrationRec18_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec19_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec19_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec2_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec2_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec2_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec2_repo, locator := legacy, revision := some Helpers.integrationRec2_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec20_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec20_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec20_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec20_repo, locator := legacy, revision := some Helpers.integrationRec20_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec21_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec21_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec21_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec21_repo, locator := legacy, revision := some Helpers.integrationRec21_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec22_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec22_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec22_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec22_repo, locator := legacy, revision := some Helpers.integrationRec22_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec23_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec23_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec23_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec23_repo, locator := legacy, revision := some Helpers.integrationRec23_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec24_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec24_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec29_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec29_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec29_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec29_repo, locator := legacy, revision := some Helpers.integrationRec29_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec3_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec3_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec3_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec3_repo, locator := legacy, revision := some Helpers.integrationRec3_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec30_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec30_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec30_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec30_repo, locator := legacy, revision := some Helpers.integrationRec30_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec31_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec31_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec31_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec31_repo, locator := legacy, revision := some Helpers.integrationRec31_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec32_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec32_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec33_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec33_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec34_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec34_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec34_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec34_repo, locator := legacy, revision := some Helpers.integrationRec34_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec35_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec35_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec35_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec35_repo, locator := legacy, revision := some Helpers.integrationRec35_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec36_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec36_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec4_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec4_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec4_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec4_repo, locator := legacy, revision := some Helpers.integrationRec4_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec5_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec5_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec5_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec5_repo, locator := legacy, revision := some Helpers.integrationRec5_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec6_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec6_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec6_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec6_repo, locator := legacy, revision := some Helpers.integrationRec6_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec7_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec7_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec7_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec7_repo, locator := legacy, revision := some Helpers.integrationRec7_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec8_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec8_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec9_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec9_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X : Expr := .var "x"

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v (s : String) : Expr := .var s

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (n : ℤ) : Expr := .int n

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (a b : Expr) := Expr.app2 .mul a b

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (a b : Expr) := Expr.app2 .add a b

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.inv (a : Expr) := Expr.pow a (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (-1))

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.radicand := _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "b") (.pow _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 2))) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "c") (.pow _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 4)))

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.root := Expr.app2 .root _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.radicand (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 2)

abbrev _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.residual := _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 1) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.inv (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.add (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 1) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.mul (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z (-1)) (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.v "b")) (.pow _root_.OSR.Handoff.Lp39QuarticSubst.Helpers.X (_root_.OSR.Handoff.Lp39QuarticSubst.Helpers.z 2)))))

end

section
open OSR OSR.Calculus

abbrev lp40HyperRules_add := Expr.app2 .add

abbrev lp40HyperRules_mul := Expr.app2 .mul

abbrev lp40HyperRules_pow := Expr.pow

abbrev lp40HyperRules_atan := Expr.app1 .arctan

abbrev lp40HyperRules_atanh := Expr.app1 .arctanh

abbrev exp := Expr.app1 .exp

def lp40HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp41HyperRules_add := Expr.app2 .add

abbrev lp41HyperRules_mul := Expr.app2 .mul

abbrev lp41HyperRules_pow := Expr.pow

def lp41HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp42HyperRules_add := Expr.app2 .add

abbrev lp42HyperRules_mul := Expr.app2 .mul

abbrev lp42HyperRules_pow := Expr.pow

abbrev lp42HyperRules_atan := Expr.app1 .arctan

abbrev lp42HyperRules_atanh := Expr.app1 .arctanh

abbrev lp42HyperRules_root := Expr.app2 .root

abbrev lp42HyperRules_ln := Expr.app1 .ln

def lp42HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp43HyperRules_add := Expr.app2 .add

abbrev lp43HyperRules_mul := Expr.app2 .mul

abbrev lp43HyperRules_pow := Expr.pow

abbrev lp43HyperRules_atanh := Expr.app1 .arctanh

abbrev lp43HyperRules_root := Expr.app2 .root

abbrev lp43HyperRules_ln := Expr.app1 .ln

def lp43HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

end

section
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.v := Expr.var

abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.z := Expr.int

abbrev _root_.OSR.Handoff.Lp43PhaseShift.Helpers.mul := Expr.app2 .mul

end

section
open OSR OSR.Calculus

abbrev lp44HyperRules_add := Expr.app2 .add

abbrev lp44HyperRules_mul := Expr.app2 .mul

abbrev lp44HyperRules_pow := Expr.pow

def lp44HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp45HyperRules_add := Expr.app2 .add

abbrev lp45HyperRules_mul := Expr.app2 .mul

abbrev lp45HyperRules_pow := Expr.pow

abbrev lp45HyperRules_atanh := Expr.app1 .arctanh

def lp45HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp46HyperRules_add := Expr.app2 .add

abbrev lp46HyperRules_mul := Expr.app2 .mul

abbrev lp46HyperRules_pow := Expr.pow

abbrev lp46HyperRules_root := Expr.app2 .root

def lp46HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp46LogSubstitution_v := Expr.var

abbrev lp46LogSubstitution_add := Expr.app2 .add

abbrev lp46LogSubstitution_mul := Expr.app2 .mul

abbrev lp46LogSubstitution_pow := Expr.pow

abbrev lp46LogSubstitution_affine (y : Expr) := lp46LogSubstitution_add (lp46LogSubstitution_v "a") (lp46LogSubstitution_mul (lp46LogSubstitution_v "b") y)

abbrev shift := lp46LogSubstitution_add (lp46LogSubstitution_v "m") (.int 1)

abbrev coordinate := Expr.app1 .ln (lp46LogSubstitution_mul (lp46LogSubstitution_v "c") (lp46LogSubstitution_v "x"))

abbrev lp47HyperRules_add := Expr.app2 .add

abbrev lp47HyperRules_mul := Expr.app2 .mul

abbrev lp47HyperRules_pow := Expr.pow

abbrev lp47HyperRules_ln := Expr.app1 .ln

def lp47HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp47NestedExponential_v := Expr.var

abbrev lp47NestedExponential_mul := Expr.app2 .mul

abbrev u := Expr.app2 .add (lp47NestedExponential_v "a") (lp47NestedExponential_mul (lp47NestedExponential_v "b") (lp47NestedExponential_v "x"))

abbrev w := Expr.pow (lp47NestedExponential_mul (lp47NestedExponential_v "c") (.pow u (lp47NestedExponential_v "n"))) (lp47NestedExponential_v "m")

abbrev exponent := lp47NestedExponential_mul (lp47NestedExponential_v "d") w

abbrev lp47NestedExponential_input := Expr.pow (lp47NestedExponential_v "F") exponent

abbrev lp47NestedExponential_den := lp47NestedExponential_mul (lp47NestedExponential_mul (lp47NestedExponential_mul (lp47NestedExponential_v "b") (lp47NestedExponential_v "d")) w) (.app1 .ln (lp47NestedExponential_v "F"))

abbrev lp48HyperRules_add := Expr.app2 .add

abbrev lp48HyperRules_mul := Expr.app2 .mul

abbrev lp48HyperRules_pow := Expr.pow

abbrev lp48HyperRules_root := Expr.app2 .root

abbrev lp48HyperRules_ln := Expr.app1 .ln

def lp48HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp48LogProportional_v := Expr.var

abbrev lp48LogProportional_mul := Expr.app2 .mul

abbrev lp48LogProportional_add := Expr.app2 .add

abbrev lp48LogProportional_pow := Expr.pow

abbrev leftForm := lp48LogProportional_add (lp48LogProportional_v "a") (lp48LogProportional_mul (lp48LogProportional_v "b") (lp48LogProportional_v "x"))

abbrev rightForm := lp48LogProportional_add (lp48LogProportional_v "c") (lp48LogProportional_mul (lp48LogProportional_v "d") (lp48LogProportional_v "x"))

abbrev inputBase := lp48LogProportional_mul (lp48LogProportional_mul (lp48LogProportional_v "f") (lp48LogProportional_pow leftForm (lp48LogProportional_v "p"))) (lp48LogProportional_pow rightForm (lp48LogProportional_v "q"))

abbrev outputBase := lp48LogProportional_mul (lp48LogProportional_mul (lp48LogProportional_mul (lp48LogProportional_pow (lp48LogProportional_v "b") (lp48LogProportional_v "p")) (lp48LogProportional_v "f")) (lp48LogProportional_pow (lp48LogProportional_pow (lp48LogProportional_v "d") (lp48LogProportional_v "p")) (.int (-1))))
    (lp48LogProportional_pow rightForm (lp48LogProportional_add (lp48LogProportional_v "p") (lp48LogProportional_v "q")))

abbrev wrapped (B : Expr) := lp48LogProportional_mul (lp48LogProportional_v "u") (lp48LogProportional_pow (.app1 .ln (lp48LogProportional_mul (lp48LogProportional_v "e") (lp48LogProportional_pow B (lp48LogProportional_v "r")))) (lp48LogProportional_v "s"))

abbrev lp49HyperRules_add := Expr.app2 .add

abbrev lp49HyperRules_mul := Expr.app2 .mul

abbrev lp49HyperRules_pow := Expr.pow

abbrev lp49HyperRules_root := Expr.app2 .root

def lp49HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp50HyperRules_add := Expr.app2 .add

abbrev lp50HyperRules_mul := Expr.app2 .mul

abbrev lp50HyperRules_pow := Expr.pow

abbrev lp50HyperRules_atanh := Expr.app1 .arctanh

abbrev lp50HyperRules_ln := Expr.app1 .ln

def lp50HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp51HyperRules_add := Expr.app2 .add

abbrev lp51HyperRules_mul := Expr.app2 .mul

abbrev lp51HyperRules_pow := Expr.pow

abbrev lp51HyperRules_root := Expr.app2 .root

def lp51HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

abbrev lp52HyperRules_add := Expr.app2 .add

abbrev lp52HyperRules_mul := Expr.app2 .mul

abbrev lp52HyperRules_pow := Expr.pow

abbrev lp52HyperRules_root := Expr.app2 .root

def lp52HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def monomial : Expr := .pow (.var "x") (.var "n")

def factor (a b : String) (k : Expr) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) monomial)) k

def triple (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (factor "a" "b" (.var "p")) (factor "c" "d" k)) (factor "e" "f" (.var "r"))

def binomialSplit_rest : Expr := triple (.app2 .add (.var "q") (.int (-1)))

def evenPower : Expr := .pow (.app2 .add (.var "a")
  (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p")

def evenBinomial_weight (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) evenPower

def evenBinomial_coeff (v : String) : Expr := .app2 .mul (.var v) (.pow (.var "e") (.var "m"))

end

section
open Calculus

def Helpers.integrationBounds_source (legacy locator revision : String) : Provenance :=
  { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := legacy,
      revision := some "f44efdaaed1da9f7200fc19564070cc7a1e490b5", license := some "MIT" },
    { name := "Rubi", locator, revision := some revision, license := some "MIT" }] }

abbrev Helpers.integrationBounds_v (s : String) : Expr := .var s

abbrev Helpers.integrationBounds_z (n : Int) : Expr := .int n

abbrev Helpers.integrationBounds_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationBounds_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationBounds_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationBounds_root (a b : Expr) : Expr := .app2 .root a b

end

section
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec118_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec118_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec118_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec118_repo, locator := legacy, revision := some Helpers.integrationRec118_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec119_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec119_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec120_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec120_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec120_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec120_repo, locator := legacy, revision := some Helpers.integrationRec120_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec121_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec121_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec121_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec121_repo, locator := legacy, revision := some Helpers.integrationRec121_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec122_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec122_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec122_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec122_repo, locator := legacy, revision := some Helpers.integrationRec122_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec123_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec123_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec123_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec123_repo, locator := legacy, revision := some Helpers.integrationRec123_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec124_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec124_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec124_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec124_repo, locator := legacy, revision := some Helpers.integrationRec124_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec125_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec125_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec125_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec125_repo, locator := legacy, revision := some Helpers.integrationRec125_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec126_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec126_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec126_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec126_repo, locator := legacy, revision := some Helpers.integrationRec126_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec127_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec127_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec128_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec128_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec128_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec128_repo, locator := legacy, revision := some Helpers.integrationRec128_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec129_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec129_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec129_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec129_repo, locator := legacy, revision := some Helpers.integrationRec129_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec130_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec130_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec130_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec130_repo, locator := legacy, revision := some Helpers.integrationRec130_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec131_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec131_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec131_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec131_repo, locator := legacy, revision := some Helpers.integrationRec131_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec132_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec132_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec132_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec132_repo, locator := legacy, revision := some Helpers.integrationRec132_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec133_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec133_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec133_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec133_repo, locator := legacy, revision := some Helpers.integrationRec133_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec134_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec134_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec135_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec135_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec135_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec135_repo, locator := legacy, revision := some Helpers.integrationRec135_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec136_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec136_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec136_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec136_repo, locator := legacy, revision := some Helpers.integrationRec136_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec137_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec137_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec137_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec137_repo, locator := legacy, revision := some Helpers.integrationRec137_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec138_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec138_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec139_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec139_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec139_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec139_repo, locator := legacy, revision := some Helpers.integrationRec139_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec140_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec140_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec140_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec140_repo, locator := legacy, revision := some Helpers.integrationRec140_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec141_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec141_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec141_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec141_repo, locator := legacy, revision := some Helpers.integrationRec141_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec142_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec142_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec142_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec142_repo, locator := legacy, revision := some Helpers.integrationRec142_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec143_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec143_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec144_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec144_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec145_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec145_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec146_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec146_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec147_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec147_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec147_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec147_repo, locator := legacy, revision := some Helpers.integrationRec147_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec148_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec148_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec148_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec148_repo, locator := legacy, revision := some Helpers.integrationRec148_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec149_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec149_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec150_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec150_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec150_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec150_repo, locator := legacy, revision := some Helpers.integrationRec150_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec151_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec151_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec152_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec152_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec152_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec152_repo, locator := legacy, revision := some Helpers.integrationRec152_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec153_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec153_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec153_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec153_repo, locator := legacy, revision := some Helpers.integrationRec153_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec154_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec154_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec155_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec155_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec155_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec155_repo, locator := legacy, revision := some Helpers.integrationRec155_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec156_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec156_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec157_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec157_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec157_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec157_repo, locator := legacy, revision := some Helpers.integrationRec157_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec158_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec158_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec158_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec158_repo, locator := legacy, revision := some Helpers.integrationRec158_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec159_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec159_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec159_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec159_repo, locator := legacy, revision := some Helpers.integrationRec159_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec160_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec160_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec161_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec161_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec161_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec161_repo, locator := legacy, revision := some Helpers.integrationRec161_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec162_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec162_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec162_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec162_repo, locator := legacy, revision := some Helpers.integrationRec162_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec163_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec163_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec163_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec163_repo, locator := legacy, revision := some Helpers.integrationRec163_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec164_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec164_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec164_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec164_repo, locator := legacy, revision := some Helpers.integrationRec164_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec165_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec165_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec165_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec165_repo, locator := legacy, revision := some Helpers.integrationRec165_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec166_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec166_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec166_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec166_repo, locator := legacy, revision := some Helpers.integrationRec166_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec167_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec167_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec168_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec168_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec168_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec168_repo, locator := legacy, revision := some Helpers.integrationRec168_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec169_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec169_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec169_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec169_repo, locator := legacy, revision := some Helpers.integrationRec169_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec170_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec170_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec170_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec170_repo, locator := legacy, revision := some Helpers.integrationRec170_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec171_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec171_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec171_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec171_repo, locator := legacy, revision := some Helpers.integrationRec171_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec173_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec173_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec173_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec173_repo, locator := legacy, revision := some Helpers.integrationRec173_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec174_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec174_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec174_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec174_repo, locator := legacy, revision := some Helpers.integrationRec174_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec175_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec175_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec175_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec175_repo, locator := legacy, revision := some Helpers.integrationRec175_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec176_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec176_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec176_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec176_repo, locator := legacy, revision := some Helpers.integrationRec176_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec177_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec177_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec177_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec177_repo, locator := legacy, revision := some Helpers.integrationRec177_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec178_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec178_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec178_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec178_repo, locator := legacy, revision := some Helpers.integrationRec178_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec179_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec179_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec179_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec179_repo, locator := legacy, revision := some Helpers.integrationRec179_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec180_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec180_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec180_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec180_repo, locator := legacy, revision := some Helpers.integrationRec180_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec181_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec181_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec181_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec181_repo, locator := legacy, revision := some Helpers.integrationRec181_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec182_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec182_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec182_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec182_repo, locator := legacy, revision := some Helpers.integrationRec182_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec183_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec183_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec183_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec183_repo, locator := legacy, revision := some Helpers.integrationRec183_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec184_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec184_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec184_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec184_repo, locator := legacy, revision := some Helpers.integrationRec184_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec185_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec185_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec185_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec185_repo, locator := legacy, revision := some Helpers.integrationRec185_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec186_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec186_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec186_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec186_repo, locator := legacy, revision := some Helpers.integrationRec186_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec187_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec187_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec187_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec187_repo, locator := legacy, revision := some Helpers.integrationRec187_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec188_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec188_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec188_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec188_repo, locator := legacy, revision := some Helpers.integrationRec188_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec189_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec189_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec189_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec189_repo, locator := legacy, revision := some Helpers.integrationRec189_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec190_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec190_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec190_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec190_repo, locator := legacy, revision := some Helpers.integrationRec190_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec191_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec191_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec191_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec191_repo, locator := legacy, revision := some Helpers.integrationRec191_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec192_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec192_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec192_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec192_repo, locator := legacy, revision := some Helpers.integrationRec192_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec193_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec193_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec193_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec193_repo, locator := legacy, revision := some Helpers.integrationRec193_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec194_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec194_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec194_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec194_repo, locator := legacy, revision := some Helpers.integrationRec194_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec195_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec195_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec195_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec195_repo, locator := legacy, revision := some Helpers.integrationRec195_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.integrationRec196_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integrationRec196_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

def Helpers.integrationRec196_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integrationRec196_repo, locator := legacy, revision := some Helpers.integrationRec196_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open Calculus

def Helpers.integrationRecovered_source (legacy locator revision : String) : Provenance :=
  { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := legacy,
      revision := some "155e92f4dd42b84291dcd3516f4b932857923b98", license := some "MIT" },
    { name := "Rubi", locator, revision := some revision, license := some "MIT" }] }

abbrev Helpers.integrationRecovered_v (s : String) : Expr := .var s

abbrev Helpers.integrationRecovered_z (n : Int) : Expr := .int n

abbrev Helpers.integrationRecovered_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integrationRecovered_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integrationRecovered_pow (a b : Expr) : Expr := .pow a b

abbrev Helpers.integrationRecovered_root (a b : Expr) : Expr := .app2 .root a b

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def linearParts_affine (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

def raised : Expr := .pow (linearParts_affine "a" "b") (.app2 .add (.var "m") (.int 1))

def linearParts_pair : Expr := .app2 .mul (.pow (linearParts_affine "c" "d") (.var "n")) (.pow (linearParts_affine "e" "f") (.var "p"))

def inverse : Expr := .pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))

def primitive : Expr := .app2 .mul (.app2 .mul raised linearParts_pair) inverse

def slope (a b k : String) : Expr := .app2 .mul (.app2 .mul (.var k)
  (.pow (linearParts_affine a b) (.app2 .add (.var k) (.int (-1))))) (.var b)

def linearParts_residual : Expr := .app2 .mul raised (.app2 .add
  (.app2 .mul (slope "c" "d" "n") (.pow (linearParts_affine "e" "f") (.var "p")))
  (.app2 .mul (.pow (linearParts_affine "c" "d") (.var "n")) (slope "e" "f" "p")))

def linearParts_coeff : Expr := .app2 .mul (.int (-1)) inverse

def halfLog (u : Expr) : Expr :=
  .app2 .mul (.app1 .ln (.app2 .mul u u)) (.pow (.int 2) (.int (-1)))

def logTerm (u : Expr) : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b")
  (.app1 .ln (.app2 .mul (.var "c") (.pow u (.var "n")))))

def logPower (u : Expr) : Expr := .pow (logTerm u) (.var "p")

end

section
open OSR OSR.Calculus Filter Topology

abbrev a : Expr := .var "a"

abbrev x : Expr := .var "x"

abbrev n : Expr := .var "n"

abbrev lp39HyperRules_add := Expr.app2 .add

abbrev lp39HyperRules_mul := Expr.app2 .mul

abbrev one : Expr := .int 1

abbrev mone : Expr := .int (-1)

abbrev two : Expr := .int 2

abbrev inv (v : Expr) := Expr.pow v mone

abbrev y := lp39HyperRules_mul a x

abbrev oddHalf := lp39HyperRules_mul (lp39HyperRules_add n (lp39HyperRules_mul mone one)) (inv two)

abbrev plusHalf := lp39HyperRules_mul (lp39HyperRules_add n one) (inv two)

abbrev src := Expr.app1 .exp (lp39HyperRules_mul n (.app1 .arctanh y))

abbrev num := Expr.pow (lp39HyperRules_add one y) plusHalf

abbrev lp39HyperRules_den := lp39HyperRules_mul (.pow (lp39HyperRules_add one (lp39HyperRules_mul (lp39HyperRules_mul mone a) x)) oddHalf)
  (.app2 .root (lp39HyperRules_add one (lp39HyperRules_mul (lp39HyperRules_mul mone (.pow a two)) (.pow x two))) two)

def path := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m"

def lp39HyperRules_revision := "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4"

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def cubicPrimitive : Expr :=
  let x := Expr.var "x"
  let pair := fun u v => Expr.app2 .mul (.var u) (.var v)
  let step := fun n u v => Expr.app2 .add (.app2 .mul (.int n) u) (.app2 .mul x v)
  let cubic := Expr.app2 .mul (.int 3) (pair "c" "e")
  let quad := step 4 (.app2 .add (pair "b" "e") (pair "c" "d")) cubic
  let lin := step 6 (.app2 .add (pair "a" "e") (pair "b" "d")) quad
  .app2 .div (.app2 .mul x (step 12 (pair "a" "d") lin)) (.int 12)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def constantPower : Expr := .pow (.var "a") (.var "m")

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def xn (k : String) : Expr := .pow (.var "x") (.var k)

def trinomial : Expr := .pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (xn "n")))
  (.app2 .mul (.var "c") (xn "n2"))) (.var "p")

def trinomialWeight_weight (k : Expr) : Expr := .app2 .mul (.pow (.var "x") k) trinomial

def trinomialWeight_coeff (k : String) : Expr := .app2 .mul (.var k) (.pow (.var "f") (.var "m"))

def total : Expr := .app2 .add (.var "m") (.var "n")

def ratio (b d : String) : Expr := .app2 .mul (.var d) (.pow (.var b) (.int (-1)))

def offset (a b c d : String) : Expr := .app2 .sub (.var c) (.app2 .mul (.var a) (ratio b d))

def combine (a b c d : String) : Expr := .app2 .add
  (.app2 .mul (offset a b c d) (.var "I1")) (.app2 .mul (ratio b d) (.var "I2"))

def increment (k : String) : Expr := .app2 .add (.var k) (.int 1)

def decrement (k : String) : Expr := .app2 .add (.var k) (.int (-1))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def pairOfPowers (k : Expr) : Expr :=
  .app2 .mul (.pow (linearParts_affine "c" "d") k) (.pow (linearParts_affine "e" "f") (.var "p"))

def outer (op : Op1) (k : String) (u : Expr) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 op u))) (.var k)

def linear : Expr := .pow (linearParts_affine "e" "f") (.var "m")

def onePower : Expr := .pow (linearParts_affine "d" "e") (.var "m")

def twoPowers : Expr := .app2 .mul onePower (.pow (linearParts_affine "f" "g") (.var "n"))

def constantFactor_scalar : Expr := .pow (.var "a") (.var "p")

def expTerm (u : Expr) : Expr := .app1 .exp (.app2 .mul (.var "n")
  (.app1 .arctanh (.app2 .mul (.var "c") u)))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def productInv : Expr := .app2 .mul (.int 1)
  (.pow (.app2 .mul (linearParts_affine "a" "b") (linearParts_affine "c" "d")) (.int (-1)))

def det : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))

def linearSplit_rest : Expr := .app2 .mul (.app2 .mul (.pow (linearParts_affine "a" "b") (.var "m"))
  (.pow (linearParts_affine "c" "d") (.app2 .add (.var "n") (.int (-1))))) (.pow (linearParts_affine "e" "f") (.var "p"))

def result : Expr := .app2 .add (.app2 .mul (.var "c") (.var "I1")) (.app2 .mul (.var "d") (.var "I2"))

def residuals : List (String × Expr) := [("I1", linearSplit_rest), ("I2", .app2 .mul (.var "x") linearSplit_rest)]

/-- The twelve disjunctions shared by both pairs, in source order. -/
def alternatives : List Cond :=
  ["m", "n", "p"].flatMap fun k =>
    [Expr.var "m", .app2 .add (.var "n") (.var "p")].flatMap fun u =>
      [Expr.var "p", .app2 .add (.var "m") (.var "n")].map fun v =>
        .or (.or (.int (.app2 .mul (.int 2) (.var k))) (.int u)) (.int v)

def numerator (k : Expr) : Expr := .app2 .mul
  (.app2 .mul (linearParts_affine "a" "b") (.pow (linearParts_affine "c" "d") k)) (.pow (linearParts_affine "e" "f") (.var "p"))

def multiplier : Expr := .pow (ratio "b" "d") (.var "q")

def merged : Expr := .app2 .mul (factor "a" "b" (.app2 .add (.var "p") (.var "q")))
  (factor "e" "f" (.var "r"))

def remaining : Expr := .app2 .mul (factor "c" "d" (.var "q")) (factor "e" "f" (.var "r"))

def binomialMerge_scalar : Expr := .pow (.var "a") (.var "p")

def binomialTransfer_pair (k : Expr) := Expr.app2 .mul (factor "a" "b" k) (factor "c" "d" (.var "q"))

def body : Expr := .app2 .mul (binomialTransfer_pair (.var "p"))
  (.app2 .add (.var "e") (.app2 .mul (.var "f") monomial))

def parts : List (String × Expr) := [("I1", binomialTransfer_pair (.var "p")), ("I2", binomialTransfer_pair (increment "p"))]

def three (m n : Expr) : Expr := .app2 .mul
  (.app2 .mul (.pow (linearParts_affine "a" "b") m) (.pow (linearParts_affine "c" "d") n)) (.pow (linearParts_affine "e" "f") (.var "p"))

def lowerMiddle : List (String × Expr) :=
  [("I1", three (.var "m") (decrement "n")), ("I2", three (increment "m") (decrement "n"))]

def term (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (logTerm (.var "x")) k)

def denom : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "n")) (increment "p")

def lifted : Expr := term (increment "p")

def first : Expr := .app2 .mul (.app2 .mul (.var "x") lifted) (.pow denom (.int (-1)))

def logRaise_coeff : Expr := .app2 .mul (.app1 .neg (increment "m")) (.pow denom (.int (-1)))

end

section
open OSR OSR.Calculus

abbrev lp49ExpSplit_v := Expr.var

abbrev lp49ExpSplit_mul := Expr.app2 .mul

abbrev lp49ExpSplit_add := Expr.app2 .add

abbrev lp49ExpSplit_ln := Expr.app1 .ln

abbrev lp49ExpSplit_pow := Expr.pow

abbrev e0 := lp49ExpSplit_mul (lp49ExpSplit_v "a") (lp49ExpSplit_add (lp49ExpSplit_v "v") (lp49ExpSplit_mul (lp49ExpSplit_v "b") (lp49ExpSplit_ln (lp49ExpSplit_v "z"))))

abbrev e1 := lp49ExpSplit_mul (lp49ExpSplit_v "a") (lp49ExpSplit_v "v")

abbrev e2 := lp49ExpSplit_mul (lp49ExpSplit_mul (lp49ExpSplit_v "a") (lp49ExpSplit_v "b")) (lp49ExpSplit_ln (lp49ExpSplit_v "F"))

abbrev lp49ExpSplit_input := lp49ExpSplit_mul (lp49ExpSplit_v "u") (lp49ExpSplit_pow (lp49ExpSplit_v "F") e0)

abbrev lp49ExpSplit_residual := lp49ExpSplit_mul (lp49ExpSplit_mul (lp49ExpSplit_v "u") (lp49ExpSplit_pow (lp49ExpSplit_v "F") e1)) (lp49ExpSplit_pow (lp49ExpSplit_v "z") e2)

end

section
open OSR OSR.Calculus Filter Topology

abbrev lp49LogSwap_v := Expr.var

abbrev expo (s : String) := Expr.app2 .mul (lp49LogSwap_v "a") (.app1 .ln (lp49LogSwap_v s))

abbrev power (s t : String) := Expr.pow (lp49LogSwap_v s) (expo t)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def scaled (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
  (factor "a" "b" k)

def binomialBody : Expr := .app2 .mul (scaled (.var "p"))
  (.app2 .add (.var "c") (.app2 .mul (.var "d") monomial))

def binomialInts : List (String × Expr) := [("I1", scaled (.var "p")), ("I2", scaled (increment "p"))]

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def quadratic : Expr := .pow (.app2 .add (linearParts_affine "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")

def mixedTransfer_weighted (k : Expr) : Expr := .app2 .mul (.pow (linearParts_affine "d" "e") k) quadratic

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def disc : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))
  (.app2 .mul (.var "b") (.var "b"))

def sTerm : Expr := .app2 .sub (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e"))
  (.app2 .mul (.var "b") (.var "d"))

def tTerm : Expr := .app2 .sub (.app2 .mul (.var "b") (.var "e"))
  (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d"))

def reciprocal : Expr := .pow (.app2 .mul (increment "p") disc) (.int (-1))

def raisedQ : Expr := .pow (.app2 .add (linearParts_affine "a" "b")
  (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (increment "p")

def leading : Expr := .app2 .mul (.app2 .mul
  (.app2 .add sTerm (.app2 .mul tTerm (.var "x"))) raisedQ) reciprocal

def quadraticHermite_coeff : Expr := .app2 .mul (.app2 .mul
  (.app2 .sub (.int (-3)) (.app2 .mul (.int 2) (.var "p"))) tTerm) reciprocal

def angle : Expr := linearParts_affine "e" "f"

def cosine : Expr := .pow (.app2 .mul (.var "g") (.app1 .cos angle)) (.var "p")

def wave (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.app1 .sin angle))

def wavePair (m n : Expr) : Expr := .app2 .mul (.pow (wave "a" "b") m) (.pow (wave "c" "d") n)

def sineTransfer_weighted (m n : Expr) : Expr := .app2 .mul (.app2 .mul cosine (.pow (wave "a" "b") m))
  (.pow (wave "c" "d") n)

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

def denominator : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "f")) (increment "m")

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

abbrev Helpers.integration_x : Expr := .var "x"

abbrev Helpers.integration_v (n : String) : Expr := .var n

abbrev Helpers.integration_ln (e : Expr) : Expr := .app1 .ln e

abbrev Helpers.integration_add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.integration_mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.integration_inv (e : Expr) : Expr := .pow e (.int (-1))

def Helpers.integration_repo : String := "OpenSymbolicRules/Integration"

def Helpers.integration_rev : String := "f84ed2a81702836c019e647e0a586b8d576ae7c6"

/-- Provenance: the converted v0.1 rule and the RUBI source it came from. -/
def Helpers.integration_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Helpers.integration_repo, locator := legacy, revision := some Helpers.integration_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def Helpers.simplification : String := "rubi:9 Miscellaneous/9.1 Integrand simplification rules"

/-- `c ln(c x^n)` as converted: `Log[c x^n]`. -/
abbrev Helpers.logCxn (c n : String) : Expr := Helpers.integration_ln (Helpers.integration_mul (Helpers.integration_v c) (.pow Helpers.integration_x (Helpers.integration_v n)))

/-- `log(d x^n)`. -/
abbrev Helpers.integration_logDxn : Expr := Helpers.logCxn "d" "n"

abbrev Helpers.integration_sq (e : Expr) : Expr := .pow e (.int 2)

abbrev Helpers.succ (n : String) : Expr := Helpers.integration_add (Helpers.integration_v n) (.int 1)

/-- `m ≠ -1`. -/
abbrev Helpers.neMinusOne (m : String) : Cond := .ne (Helpers.integration_v m) (.int (-1))

/-- `a + b log(c x^n)`. -/
abbrev Helpers.logLinear : Expr := Helpers.integration_add (Helpers.integration_v "a") (Helpers.integration_mul (Helpers.integration_v "b") (Helpers.logCxn "c" "n"))

end

end OSR.Toolkit.Statements
