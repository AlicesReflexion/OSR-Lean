module

public import OSR.Toolkit.WeakerConditions
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C7.S7.Lemmas
public import OSR.Rubi.C7.S7_3.Lemmas
public import OSR.Rubi.C7.S7_3_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.Statements
public import OSRTest.Calculus
public import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S7_3_5

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem tanhFactor_holds (C : Calc I) : rule9_listRule9Section7_3_2_constant.HoldsIn I := by
  refine Toolkit.extract C rule9_listRule9Section7_3_2_constant.conditions Toolkit.Statements.linear (Toolkit.Statements.outer .arctanh "p" (Toolkit.Statements.linearParts_affine "c" "d"))
    (Toolkit.Statements.outer .arctanh "p" (.var "c")) (by decide) (by simp [Toolkit.Statements.linear, Toolkit.Statements.linearParts_affine, Defined, Ok, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rule9_listRule9Section7_3_2_constant])
  norm_num [Cond.Holds, Defined, eval] at hd
  simp [Toolkit.Statements.outer, Toolkit.Statements.linearParts_affine, Defined, eval, hd]

theorem rule9_listRule9Section7_3_2_constant_real : rule9_listRule9Section7_3_2_constant.Holds .real :=
  tanhFactor_holds Calc.real

theorem rule9_listRule9Section7_3_2_constant_complex : rule9_listRule9Section7_3_2_constant.Holds .complex :=
  tanhFactor_holds Calc.complex

theorem rule9_listRule9_constant_real : rule9_listRule9_constant.Holds .real :=
  tanhFactor_holds Calc.real

theorem rule9_listRule9_constant_complex : rule9_listRule9_constant.Holds .complex :=
  tanhFactor_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_2_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_listRule9Section7_3_2_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r9_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19318
  description := "RUBI 7.3.2 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule9_listRule9Section7_3_2_nondegenerate_complex : rule9_listRule9Section7_3_2_nondegenerate.Holds .complex := by
  refine S7.affine rule9_listRule9Section7_3_2_nondegenerate.body rule9_listRule9Section7_3_2_nondegenerate.integrals.head!.2 rule9_listRule9Section7_3_2_nondegenerate.conditions
    (by simp [rule9_listRule9Section7_3_2_nondegenerate]) ?_
  intro env hd v
  simp [rule9_listRule9Section7_3_2_nondegenerate, Defined, eval, Toolkit.complex_toInt_neg_one, hd, S7.cancel env hd]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_5_r9 with non-degeneracy conditions (numerically checked) -/
def rule9_listRule9_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r9_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19701
  description := "RUBI 7.3.5 #9"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule9_listRule9_nondegenerate_complex : rule9_listRule9_nondegenerate.Holds .complex :=
  rule9_listRule9Section7_3_2_nondegenerate_complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_7_3_2_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_listRule1Section7_3_2_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r1_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19061
  description := "RUBI 7.3.2 #1"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#1"

/-- integration.rubi_7_3_2_r10 with non-degeneracy conditions (numerically checked) -/
def rule10_listRule10Section7_3_2_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r10_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19062
  description := "RUBI 7.3.2 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#10"

/-- integration.rubi_7_3_2_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_listRule2Section7_3_2_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19704
  description := "RUBI 7.3.2 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#2"

/-- integration.rubi_7_3_2_r5_b with non-degeneracy conditions (numerically checked) -/
def rule5_bNondegenerate : CRule where
  id := "integration.rubi_7_3_2_r5_b_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19638
  description := "RUBI 7.3.2 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#5"

/-- integration.rubi_7_3_2_r6_b with non-degeneracy conditions (numerically checked) -/
def rule6_bNondegenerate : CRule where
  id := "integration.rubi_7_3_2_r6_b_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19383
  description := "RUBI 7.3.2 #6"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#6"

/-- integration.rubi_7_3_2_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_listRule7Section7_3_2_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r7_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10032
  description := "RUBI 7.3.2 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#7"

/-- integration.rubi_7_3_2_r8 with non-degeneracy conditions (numerically checked) -/
def rule8_listRule8Section7_3_2_nondegenerate : CRule where
  id := "integration.rubi_7_3_2_r8_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15211
  description := "RUBI 7.3.2 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#8"

/-- integration.rubi_7_3_5_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_listRule1_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r1_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19635
  description := "RUBI 7.3.5 #1"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#1"

/-- integration.rubi_7_3_5_r10 with non-degeneracy conditions (numerically checked) -/
def rule10_listRule10_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r10_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19636
  description := "RUBI 7.3.5 #10"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:10" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#10"

/-- integration.rubi_7_3_5_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_listRule2_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r2_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19380
  description := "RUBI 7.3.5 #2"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:2" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#2"

/-- integration.rubi_7_3_5_r5 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r5_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19315
  description := "RUBI 7.3.5 #5"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#5"

/-- integration.rubi_7_3_5_r6 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r6_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19059
  description := "RUBI 7.3.5 #6"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#6"

/-- integration.rubi_7_3_5_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_listRule7_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r7_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10134
  description := "RUBI 7.3.5 #7"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:7" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#7"

/-- integration.rubi_7_3_5_r8 with non-degeneracy conditions (numerically checked) -/
def rule8_listRule8_nondegenerate : CRule where
  id := "integration.rubi_7_3_5_r8_nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15219
  description := "RUBI 7.3.5 #8"
  provenance := migrated "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:8" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule1_listRule1Section7_3_2_nondegenerate_real : rule1_listRule1Section7_3_2_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule1_listRule1Section7_3_2_nondegenerate.conditions
    rule1_listRule1Section7_3_2_nondegenerate.body rule1_listRule1Section7_3_2_nondegenerate.result rule1_listRule1Section7_3_2_nondegenerate.integrals
    rule1_listRule1Section7_3_2_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule1_listRule1Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule1_listRule1Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_listRule1Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_listRule1Section7_3_2_nondegenerate.body →
      -1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1 := by
    intro w h
    simp [rule1_listRule1Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkp, hk0] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t), -1 < u ∧ u < 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
    exact ⟨hu, hv⟩
  have hsub : substAt Interp.real env rule1_listRule1Section7_3_2_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule1_listRule1Section7_3_2_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule1_listRule1Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule1_listRule1Section7_3_2_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkp, hk0, hu.1, hu.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule1_listRule1Section7_3_2_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule1_listRule1Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkp]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule1_listRule1Section7_3_2_nondegenerate.integrals.map (·.1))
            rule1_listRule1Section7_3_2_nondegenerate.substs Φ "x" w) rule1_listRule1Section7_3_2_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule1_listRule1Section7_3_2_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule1_listRule1Section7_3_2_nondegenerate, eval, Interp.real, hkp]
      field_simp

theorem rule1_listRule1_nondegenerate_real : rule1_listRule1_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule1_listRule1_nondegenerate.conditions
    rule1_listRule1_nondegenerate.body rule1_listRule1_nondegenerate.result rule1_listRule1_nondegenerate.integrals
    rule1_listRule1_nondegenerate.substs
  exact rule1_listRule1Section7_3_2_nondegenerate_real

theorem rule2_listRule2Section7_3_2_nondegenerate_real : rule2_listRule2Section7_3_2_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule2_listRule2Section7_3_2_nondegenerate.conditions
    rule2_listRule2Section7_3_2_nondegenerate.body rule2_listRule2Section7_3_2_nondegenerate.result rule2_listRule2Section7_3_2_nondegenerate.integrals
    rule2_listRule2Section7_3_2_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule2_listRule2Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule2_listRule2Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_listRule2Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_listRule2Section7_3_2_nondegenerate.body →
      env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rule2_listRule2Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t), u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
    exact ⟨h0, hu, hv⟩
  have hsub : substAt Interp.real env rule2_listRule2Section7_3_2_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule2_listRule2Section7_3_2_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule2_listRule2Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule2_listRule2Section7_3_2_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkp, hk0, Toolkit.intValue_real_neg_one, hu.1, hu.2.1, hu.2.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule2_listRule2Section7_3_2_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule2_listRule2Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule2_listRule2Section7_3_2_nondegenerate.integrals.map (·.1))
            rule2_listRule2Section7_3_2_nondegenerate.substs Φ "x" w) rule2_listRule2Section7_3_2_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule2_listRule2Section7_3_2_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule2_listRule2Section7_3_2_nondegenerate, eval, Interp.real, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rule2_listRule2_nondegenerate_real : rule2_listRule2_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule2_listRule2_nondegenerate.conditions
    rule2_listRule2_nondegenerate.body rule2_listRule2_nondegenerate.result rule2_listRule2_nondegenerate.integrals
    rule2_listRule2_nondegenerate.substs
  exact rule2_listRule2Section7_3_2_nondegenerate_real

theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule5_nondegenerate.conditions
    rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals
    rule5_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule5_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hrel : env "d" * env "e" = env "c" * env "f" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0))
      (by simp [rule5_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    linear_combination -hrel
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rule5_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0] at h
    tauto
  obtain ⟨hm0, h1, h2⟩ := hD t hF.self_of_nhds
  have hcf : ContinuousAt (fun u : ℝ => env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (-1 < u ∧ u < 1) := by
    by_cases hmn : m < 0
    · have hv : env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv),
        isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u h0 hu hv
      exact ⟨fun _ => h0, hu, hv⟩
    · filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
      exact ⟨fun h => absurd h hmn, hu, hv⟩
  have hsub : substAt Interp.real env rule5_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule5_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule5_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at hu
      simp [Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule5_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule5_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "f" * (env "c" + env "d" * t) * (env "d")⁻¹) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule5_nondegenerate.integrals.map (·.1))
            rule5_nondegenerate.substs Φ "x" w) rule5_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule5_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp only [hlin]
      simp [rule5_nondegenerate, eval, Interp.real, hkm, hkp]
      field_simp

theorem rule5_bNondegenerate_real : rule5_bNondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule5_bNondegenerate.conditions
    rule5_bNondegenerate.body rule5_bNondegenerate.result rule5_bNondegenerate.integrals
    rule5_bNondegenerate.substs
  exact rule5_nondegenerate_real

theorem rule9_listRule9Section7_3_2_nondegenerate_real : rule9_listRule9Section7_3_2_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule9_listRule9Section7_3_2_nondegenerate.conditions
    rule9_listRule9Section7_3_2_nondegenerate.body rule9_listRule9Section7_3_2_nondegenerate.result rule9_listRule9Section7_3_2_nondegenerate.integrals
    rule9_listRule9Section7_3_2_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule9_listRule9Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule9_listRule9Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_listRule9Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_listRule9Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule9_listRule9Section7_3_2_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rule9_listRule9Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0] at h
    tauto
  obtain ⟨hm0, h1, h2⟩ := hD t hF.self_of_nhds
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (-1 < u ∧ u < 1) := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv),
        isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u h0 hu hv
      exact ⟨fun _ => h0, hu, hv⟩
    · filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
      exact ⟨fun h => absurd h hmn, hu, hv⟩
  have hsub : substAt Interp.real env rule9_listRule9Section7_3_2_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule9_listRule9Section7_3_2_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule9_listRule9Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule9_listRule9Section7_3_2_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule9_listRule9Section7_3_2_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule9_listRule9Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule9_listRule9Section7_3_2_nondegenerate.integrals.map (·.1))
            rule9_listRule9Section7_3_2_nondegenerate.substs Φ "x" w) rule9_listRule9Section7_3_2_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule9_listRule9Section7_3_2_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule9_listRule9Section7_3_2_nondegenerate, eval, Interp.real, hkm, hkp]
      field_simp

theorem rule9_listRule9_nondegenerate_real : rule9_listRule9_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule9_listRule9_nondegenerate.conditions
    rule9_listRule9_nondegenerate.body rule9_listRule9_nondegenerate.result rule9_listRule9_nondegenerate.integrals
    rule9_listRule9_nondegenerate.substs
  exact rule9_listRule9Section7_3_2_nondegenerate_real

theorem rule10_listRule10Section7_3_2_nondegenerate_real : rule10_listRule10Section7_3_2_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule10_listRule10Section7_3_2_nondegenerate.conditions
    rule10_listRule10Section7_3_2_nondegenerate.body rule10_listRule10Section7_3_2_nondegenerate.result rule10_listRule10Section7_3_2_nondegenerate.integrals
    rule10_listRule10Section7_3_2_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule10_listRule10Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule10_listRule10Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_listRule10Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_listRule10Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
      env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    ring
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule10_listRule10Section7_3_2_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rule10_listRule10Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hm0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hcf : ContinuousAt (fun u : ℝ => (env "d" * env "e" + -(env "c" * env "f")) *
      (env "d")⁻¹ + env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
        env "f" * u * (env "d")⁻¹ ≠ 0) ∧ u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    by_cases hmn : m < 0
    · have hv : (env "d" * env "e" + -(env "c" * env "f")) * (env "d")⁻¹ +
          env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), eventually_ne_nhds h0,
        hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u hz h0 hu hv
      exact ⟨fun _ => hz, h0, hu, hv⟩
    · filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
      exact ⟨fun h => absurd h hmn, h0, hu, hv⟩
  have hsub : substAt Interp.real env rule10_listRule10Section7_3_2_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule10_listRule10Section7_3_2_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule10_listRule10Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule10_listRule10Section7_3_2_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2.1, hu.2.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule10_listRule10Section7_3_2_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule10_listRule10Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "e" + env "f" * t) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one, hlin]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule10_listRule10Section7_3_2_nondegenerate.integrals.map (·.1))
            rule10_listRule10Section7_3_2_nondegenerate.substs Φ "x" w) rule10_listRule10Section7_3_2_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule10_listRule10Section7_3_2_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rule10_listRule10Section7_3_2_nondegenerate, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rule10_listRule10_nondegenerate_real : rule10_listRule10_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule10_listRule10_nondegenerate.conditions
    rule10_listRule10_nondegenerate.body rule10_listRule10_nondegenerate.result rule10_listRule10_nondegenerate.integrals
    rule10_listRule10_nondegenerate.substs
  exact rule10_listRule10Section7_3_2_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- `artanh(c + d x)` has derivative `d / (1 - (c + d x)^2)`. -/
theorem hasDerivAt_artanh_lin {c d t : ℝ} (h1 : -1 < c + d * t) (h2 : c + d * t < 1) :
    HasDerivAt (fun w => Real.artanh (c + d * w)) (d * (1 - (c + d * t) ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t (Toolkit.hasDerivAt_real_linear c d t)
  refine h.congr_deriv ?_
  ring

/-- `artanh(1/(c + d x))` has derivative `d / (1 - (c + d x)^2)`. -/
theorem hasDerivAt_artanh_inv_lin {c d t : ℝ} (h0 : c + d * t ≠ 0)
    (h1 : -1 < (c + d * t)⁻¹) (h2 : (c + d * t)⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c + d * w)⁻¹) (d * (1 - (c + d * t) ^ 2)⁻¹) t := by
  have h := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
    ((Toolkit.hasDerivAt_real_linear c d t).inv h0)
  refine h.congr_deriv ?_
  have hY : 1 - (c + d * t) ^ 2 ≠ 0 := by
    have hlt : ((c + d * t)⁻¹) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
    have hp : 0 < (c + d * t) ^ 2 := by positivity
    rw [inv_pow, inv_lt_one₀ hp] at hlt
    linarith
  have hY3 : (c + d * t) ^ 2 - 1 ≠ 0 := by intro h; apply hY; linarith
  rw [inv_pow, show (1 - ((c + d * t) ^ 2)⁻¹) = ((c + d * t) ^ 2 - 1) / (c + d * t) ^ 2 by
    field_simp]
  rw [show (1 - (c + d * t) ^ 2) = -((c + d * t) ^ 2 - 1) by ring]
  field_simp

theorem rule7_listRule7Section7_3_2_nondegenerate_real : rule7_listRule7Section7_3_2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7_listRule7Section7_3_2_nondegenerate.conditions rule7_listRule7Section7_3_2_nondegenerate.body
    rule7_listRule7Section7_3_2_nondegenerate.result rule7_listRule7Section7_3_2_nondegenerate.integrals
  intro env hc t hF
  have hW : env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rule7_listRule7Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule7_listRule7Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hmneg : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule7_listRule7Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hf, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_listRule7Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_listRule7Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmneg
    exact_mod_cast this
  have hj0 : j < 0 := by omega
  have hj1 : j + 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule7_listRule7Section7_3_2_nondegenerate.body →
      env "e" + env "f" * w ≠ 0 ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rule7_listRule7Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0, hj0] at h
    tauto
  obtain ⟨hL0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_listRule7Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hLw, hw1, hw2⟩ := hD w hw
    have hq := Toolkit.one_sub_sq_ne_zero_of_mem hw1 hw2
    simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw1, hw2, hLw,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨hLw, hw1, hw2⟩ := hD w hw
    simp [rule7_listRule7Section7_3_2_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, hf, hm1, hk0,
      hw1, hw2, hLw]
  · simp only [rule7_listRule7Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ (k - 1) *
        (1 - (env "c" + env "d" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule7_listRule7Section7_3_2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_listRule7Section7_3_2_nondegenerate.result) =
        fun w => (env "e" + env "f" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * w)) ^ k *
            (env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule7_listRule7Section7_3_2_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule7_listRule7Section7_3_2_nondegenerate.body =
        (env "e" + env "f" * t) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k := by
      simp [rule7_listRule7Section7_3_2_nondegenerate, eval, Interp.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((hasDerivAt_artanh_lin h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inl hL0)).comp t
      (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hY := Toolkit.one_sub_sq_ne_zero_of_mem h1 h2
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k = R1
    generalize (env "e" + env "f" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ (j + 1) = P1
    generalize env "c" + env "d" * t = y at hY ⊢
    field_simp
    ring

theorem rule7_listRule7_nondegenerate_real : rule7_listRule7_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7_listRule7_nondegenerate.conditions rule7_listRule7_nondegenerate.body
    rule7_listRule7_nondegenerate.result rule7_listRule7_nondegenerate.integrals
  exact rule7_listRule7Section7_3_2_nondegenerate_real

theorem rule8_listRule8Section7_3_2_nondegenerate_real : rule8_listRule8Section7_3_2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule8_listRule8Section7_3_2_nondegenerate.conditions rule8_listRule8Section7_3_2_nondegenerate.body
    rule8_listRule8Section7_3_2_nondegenerate.result rule8_listRule8Section7_3_2_nondegenerate.integrals
  intro env hc t hF
  have hW : env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rule8_listRule8Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule8_listRule8Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hmneg : env "m" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rule8_listRule8Section7_3_2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hf, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_listRule8Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule8_listRule8Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj : j < -1 := by
    have : (j : ℝ) < -1 := hm ▸ hmneg
    exact_mod_cast this
  have hj0 : j < 0 := by omega
  have hj1 : j + 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule8_listRule8Section7_3_2_nondegenerate.body →
      env "e" + env "f" * w ≠ 0 ∧ env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rule8_listRule8Section7_3_2_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0, hj0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hL0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8_listRule8Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hLw, hw0, hw1, hw2⟩ := hD w hw
    have hq := Toolkit.one_sub_sq_ne_zero_of_inv_mem hw1 hw2
    simp [Defined, eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1', hw0, hw1, hw2, hLw,
      sub_eq_add_neg] at hq ⊢
    exact hq
  · filter_upwards [hF] with w hw
    obtain ⟨hLw, hw0, hw1, hw2⟩ := hD w hw
    simp [rule8_listRule8Section7_3_2_nondegenerate, Defined, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one, hf, hm1, hk0,
      hw0, hw1, hw2, hLw]
  · simp only [rule8_listRule8Section7_3_2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ (k - 1) *
        (1 - (env "c" + env "d" * t) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule8_listRule8Section7_3_2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule8_listRule8Section7_3_2_nondegenerate.result) =
        fun w => (env "e" + env "f" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * w)⁻¹) ^ k *
            (env "f" * (env "m" + 1))⁻¹ +
          -env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rule8_listRule8Section7_3_2_nondegenerate, eval, recEnv, Interp.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule8_listRule8Section7_3_2_nondegenerate.body =
        (env "e" + env "f" * t) ^ j *
          (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k := by
      simp [rule8_listRule8Section7_3_2_nondegenerate, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    have hA := ((hasDerivAt_artanh_inv_lin h0 h1 h2).const_mul (env "b")).const_add (env "a")
    have hP := (hasDerivAt_zpow (j + 1) _ (Or.inl hL0)).comp t
      (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "p" := hp.symm
    rw [hjr, hkr]
    have hY := Toolkit.one_sub_sq_ne_zero_of_inv_mem h1 h2
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k = R1
    generalize (env "e" + env "f" * t) ^ j = P
    generalize (env "e" + env "f" * t) ^ (j + 1) = P1
    generalize env "c" + env "d" * t = y at hY ⊢
    field_simp
    ring

theorem rule8_listRule8_nondegenerate_real : rule8_listRule8_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule8_listRule8_nondegenerate.conditions rule8_listRule8_nondegenerate.body
    rule8_listRule8_nondegenerate.result rule8_listRule8_nondegenerate.integrals
  exact rule8_listRule8Section7_3_2_nondegenerate_real

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule6_nondegenerate.conditions
    rule6_nondegenerate.body rule6_nondegenerate.result rule6_nondegenerate.integrals
    rule6_nondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real] using h
  have hrel : env "d" * env "e" = env "c" * env "f" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0))
      (by simp [rule6_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    linear_combination -hrel
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6_nondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        env "c" + env "d" * w ≠ 0 ∧
        (-1 < (env "c" + env "d" * w)⁻¹ ∧ (env "c" + env "d" * w)⁻¹ < 1) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one] at h
    tauto
  obtain ⟨hm0, h0, h1, h2⟩ := hD t hF.self_of_nhds
  have hinv : ContinuousAt (fun u : ℝ => u⁻¹) (env "c" + env "d" * t) :=
    continuousAt_inv₀ h0
  have hcf : ContinuousAt (fun u : ℝ => env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → env "f" * u * (env "d")⁻¹ ≠ 0) ∧ u ≠ 0 ∧ (-1 < u⁻¹ ∧ u⁻¹ < 1) := by
    by_cases hmn : m < 0
    · have hv : env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv), eventually_ne_nhds h0,
        hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u hz h0 hu hv
      exact ⟨fun _ => hz, h0, hu, hv⟩
    · filter_upwards [eventually_ne_nhds h0, hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
        hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2)] with u h0 hu hv
      exact ⟨fun h => absurd h hmn, h0, hu, hv⟩
  have hsub : substAt Interp.real env rule6_nondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rule6_nondegenerate, substAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rule6_nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at hu
      simp [Defined, eval, Interp.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2.1, hu.2.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rule6_nondegenerate, Defined, eval, Interp.real, substEnv, Toolkit.intValue_real_neg_one, hne]
    · simp only [rule6_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "f" * (env "c" + env "d" * t) * (env "d")⁻¹) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)⁻¹) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substAt, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval Interp.real
          (substEnv Interp.real env (rule6_nondegenerate.integrals.map (·.1))
            rule6_nondegenerate.substs Φ "x" w) rule6_nondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rule6_nondegenerate, substEnv, substAt, eval, Interp.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp only [hlin]
      simp [rule6_nondegenerate, eval, Interp.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      field_simp

theorem rule6_bNondegenerate_real : rule6_bNondegenerate.Holds .real := by
  show AntiderivSubstHolds Interp.real "x" rule6_bNondegenerate.conditions
    rule6_bNondegenerate.body rule6_bNondegenerate.result rule6_bNondegenerate.integrals
    rule6_bNondegenerate.substs
  exact rule6_nondegenerate_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 7.3.5 #13: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rule13_u_fractional_real : rule13_u.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule13_u.conditions
    rule13_u.body rule13_u.result
      rule13_u.integrals
  intro env hcs t hF
  simp [rule13_u, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, S7_3.ln_r, S7_3.lnD_r] at *
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨⟨⟨h1.mono fun x h => by linarith [h.1], h2, h3⟩, h1.mono fun x h => by linarith [h.2],
    h2, h3⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  have e1 : 1 + c + d * t = 1 + (c + d * t) := by ring
  have e2 : 1 + -c + -(d * t) = 1 + -(c + d * t) := by ring
  rw [S7_3.artanh_log h1.self_of_nhds, e1, e2]
  ring

/-- 7.3.5 #14: `artanh u` is half the difference of the logarithms of `1 + u` and `1 - u`. -/
theorem rule14_fractional_real : rule14.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule14.conditions
    rule14.body rule14.result
      rule14.integrals
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_arctanh_eq, Toolkit.real_arctanh_defined_iff, S7_3.ln_r, S7_3.lnD_r] at *
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hF
  have hb : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 := h0.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e1 : ∀ x, c + d * x ≠ 0 → (1 + c + d * x) * (c + d * x)⁻¹ = 1 + (c + d * x)⁻¹ := by
    intro x h
    rw [add_assoc, add_mul, mul_inv_cancel₀ h]
    ring
  have e2 : ∀ x, c + d * x ≠ 0 → (-1 + c + d * x) * (c + d * x)⁻¹ = 1 + -(c + d * x)⁻¹ := by
    intro x h
    rw [add_assoc, add_mul, mul_inv_cancel₀ h]
    ring
  refine ⟨⟨⟨⟨h0, ?_⟩, h2, h3⟩, ⟨h0, ?_⟩, h2, h3⟩, fun Φ i1 i2 => ?_⟩
  · filter_upwards [hb, h1] with x h h'
    rw [e1 x h]
    linarith [h'.1]
  · filter_upwards [hb, h1] with x h h'
    rw [e2 x h]
    linarith [h'.2]
  refine ((i1.const_mul _).fun_add ((i2.const_mul _).fun_neg)).congr_deriv ?_
  rw [S7_3.artanh_log h1.self_of_nhds, e1 t hb.self_of_nhds, e2 t hb.self_of_nhds]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #5: rewriting as another integral. -/
theorem rubi732r5yNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule5_bNondegenerate.conditions
      rule5_bNondegenerate.body rule5_bNondegenerate.result
      rule5_bNondegenerate.integrals rule5_bNondegenerate.substs := by
  intro env hcs t hF
  simp [rule5_bNondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rule5_bNondegenerate_fractional_real : rule5_bNondegenerate.HoldsF .real :=
  rubi732r5yNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule5_bNondegenerate_fractional_complex : rule5_bNondegenerate.HoldsF .complex :=
  rubi732r5yNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #9: rewriting as another integral. -/
theorem rubi732r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule9_listRule9Section7_3_2_nondegenerate.conditions
      rule9_listRule9Section7_3_2_nondegenerate.body rule9_listRule9Section7_3_2_nondegenerate.result
      rule9_listRule9Section7_3_2_nondegenerate.integrals rule9_listRule9Section7_3_2_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule9_listRule9Section7_3_2_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rule9_listRule9Section7_3_2_nondegenerate_fractional_real : rule9_listRule9Section7_3_2_nondegenerate.HoldsF .real :=
  rubi732r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule9_listRule9Section7_3_2_nondegenerate_fractional_complex : rule9_listRule9Section7_3_2_nondegenerate.HoldsF .complex :=
  rubi732r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #10: rewriting as another integral. -/
theorem rubi732r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule10_listRule10Section7_3_2_nondegenerate.conditions
      rule10_listRule10Section7_3_2_nondegenerate.body rule10_listRule10Section7_3_2_nondegenerate.result
      rule10_listRule10Section7_3_2_nondegenerate.integrals rule10_listRule10Section7_3_2_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule10_listRule10Section7_3_2_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rule10_listRule10Section7_3_2_nondegenerate_fractional_real : rule10_listRule10Section7_3_2_nondegenerate.HoldsF .real :=
  rubi732r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule10_listRule10Section7_3_2_nondegenerate_fractional_complex : rule10_listRule10Section7_3_2_nondegenerate.HoldsF .complex :=
  rubi732r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.2 #6: rewriting as another integral. -/
theorem rubi732r6yNondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule6_bNondegenerate.conditions
      rule6_bNondegenerate.body rule6_bNondegenerate.result
      rule6_bNondegenerate.integrals rule6_bNondegenerate.substs := by
  intro env hcs t hF
  simp [rule6_bNondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rule6_bNondegenerate_fractional_real : rule6_bNondegenerate.HoldsF .real :=
  rubi732r6yNondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule6_bNondegenerate_fractional_complex : rule6_bNondegenerate.HoldsF .complex :=
  rubi732r6yNondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #9: rewriting as another integral. -/
theorem tanhFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9_listRule9Section7_3_2_constant.conditions
      rule9_listRule9Section7_3_2_constant.body rule9_listRule9Section7_3_2_constant.result
      rule9_listRule9Section7_3_2_constant.integrals := by
  intro env hcs t hF
  simp [rule9_listRule9Section7_3_2_constant, Toolkit.Statements.outer, Toolkit.Statements.linear, Toolkit.Statements.linearParts_affine,
    CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arctanh c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arctanh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule9_listRule9Section7_3_2_constant_fractional_real : rule9_listRule9Section7_3_2_constant.HoldsF .real :=
  tanhFactor_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule9_listRule9Section7_3_2_constant_fractional_complex : rule9_listRule9Section7_3_2_constant.HoldsF .complex :=
  tanhFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

/-- 7.3.5 #5: rewriting as another integral. -/
theorem rubi735r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body rule5_nondegenerate.result
      rule5_nondegenerate.integrals rule5_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi735r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi735r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #9: rewriting as another integral. -/
theorem rubi735r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule9_listRule9_nondegenerate.conditions
      rule9_listRule9_nondegenerate.body rule9_listRule9_nondegenerate.result
      rule9_listRule9_nondegenerate.integrals rule9_listRule9_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule9_listRule9_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_of_closed_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh x) p :=
    (((chain (f := fun x => x) (ic.arctanh_at _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn Op1.arctanh (c + d * t)) p = W1 at *
  generalize I.fn Op1.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rule9_listRule9_nondegenerate_fractional_real : rule9_listRule9_nondegenerate.HoldsF .real :=
  rubi735r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule9_listRule9_nondegenerate_fractional_complex : rule9_listRule9_nondegenerate.HoldsF .complex :=
  rubi735r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #10: rewriting as another integral. -/
theorem rubi735r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule10_listRule10_nondegenerate.conditions
      rule10_listRule10_nondegenerate.body rule10_listRule10_nondegenerate.result
      rule10_listRule10_nondegenerate.integrals rule10_listRule10_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule10_listRule10_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rule10_listRule10_nondegenerate_fractional_real : rule10_listRule10_nondegenerate.HoldsF .real :=
  rubi735r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule10_listRule10_nondegenerate_fractional_complex : rule10_listRule10_nondegenerate.HoldsF .complex :=
  rubi735r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

/-- 7.3.5 #6: rewriting as another integral. -/
theorem rubi735r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ic : InvCalc I) (oc : OrdCalc I) :
    AntiderivSubstHoldsF I P "x" rule6_nondegenerate.conditions
      rule6_nondegenerate.body rule6_nondegenerate.result
      rule6_nondegenerate.integrals rule6_nondegenerate.substs := by
  intro env hcs t hF
  simp [rule6_nondegenerate, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_of_closed_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_of_closed_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined Op1.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn Op1.arctanh (x⁻¹)) p :=
    (((chain (f := fun x => x⁻¹) (ic.arctanh_at _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((chain (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn Op1.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn Op1.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi735r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real InvCalc.real OrdCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi735r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex InvCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 7.3.5 #9: rewriting as another integral. -/
theorem tanhMiscFactor_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule9_listRule9_constant.conditions
      rule9_listRule9_constant.body rule9_listRule9_constant.result
      rule9_listRule9_constant.integrals := by
  intro env hcs t hF
  simp [rule9_listRule9_constant, Toolkit.Statements.outer, Toolkit.Statements.linear,
    Toolkit.Statements.linearParts_affine, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn Op1.arctanh c) p = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn Op1.arctanh c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rule9_listRule9_constant_fractional_real : rule9_listRule9_constant.HoldsF .real :=
  tanhMiscFactor_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule9_listRule9_constant_fractional_complex : rule9_listRule9_constant.HoldsF .complex :=
  tanhMiscFactor_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- rubi732r3U: rewriting as the same integral. -/
theorem rubi732r3U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3_u.conditions
      rule3_u.body rule3_u.result
      rule3_u.integrals := by
  intro env hcs t hF
  simp [rule3_u, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule3_u_fractional_real : rule3_u.HoldsF .real :=
  rubi732r3U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_u_fractional_complex : rule3_u.HoldsF .complex :=
  rubi732r3U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r4U: rewriting as the same integral. -/
theorem rubi732r4U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule4_u.conditions
      rule4_u.body rule4_u.result
      rule4_u.integrals := by
  intro env hcs t hF
  simp [rule4_u, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule4_u_fractional_real : rule4_u.HoldsF .real :=
  rubi732r4U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule4_u_fractional_complex : rule4_u.HoldsF .complex :=
  rubi732r4U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r11U: rewriting as the same integral. -/
theorem rubi732r11U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule11_u.conditions
      rule11_u.body rule11_u.result
      rule11_u.integrals := by
  intro env hcs t hF
  simp [rule11_u, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule11_u_fractional_real : rule11_u.HoldsF .real :=
  rubi732r11U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule11_u_fractional_complex : rule11_u.HoldsF .complex :=
  rubi732r11U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- rubi732r12U: rewriting as the same integral. -/
theorem rubi732r12U_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12_u.conditions
      rule12_u.body rule12_u.result
      rule12_u.integrals := by
  intro env hcs t hF
  simp [rule12_u, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rule12_u_fractional_real : rule12_u.HoldsF .real :=
  rubi732r12U_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_u_fractional_complex : rule12_u.HoldsF .complex :=
  rubi732r12U_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule17_listRule17Section7_3_2_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule17_listRule17Section7_3_2.x rule17_listRule17Section7_3_2.conditions rule17_listRule17Section7_3_2.body rule17_listRule17Section7_3_2.result
      rule17_listRule17Section7_3_2.integrals rule17_listRule17Section7_3_2.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalF, show rule17_listRule17Section7_3_2.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule17_listRule17Section7_3_2_fractional_real : CRule.HoldsF rule17_listRule17Section7_3_2 .real :=
  rule17_listRule17Section7_3_2_substF PowerCalc.real PowerAlg.real

theorem rule17_listRule17Section7_3_2_fractional_complex : CRule.HoldsF rule17_listRule17Section7_3_2 .complex :=
  rule17_listRule17Section7_3_2_substF PowerCalc.complex PowerAlg.complex

theorem rule17_listRule17_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule17_listRule17.x rule17_listRule17.conditions rule17_listRule17.body rule17_listRule17.result
      rule17_listRule17.integrals rule17_listRule17.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalF, show rule17_listRule17.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule17_listRule17_fractional_real : CRule.HoldsF rule17_listRule17 .real :=
  rule17_listRule17_substF PowerCalc.real PowerAlg.real

theorem rule17_listRule17_fractional_complex : CRule.HoldsF rule17_listRule17 .complex :=
  rule17_listRule17_substF PowerCalc.complex PowerAlg.complex

theorem rule19_listRule19Section7_3_2_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule19_listRule19Section7_3_2.x rule19_listRule19Section7_3_2.conditions rule19_listRule19Section7_3_2.body rule19_listRule19Section7_3_2.result
      rule19_listRule19Section7_3_2.integrals rule19_listRule19Section7_3_2.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule19_listRule19Section7_3_2.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule19_listRule19Section7_3_2_fractional_real : CRule.HoldsF rule19_listRule19Section7_3_2 .real :=
  rule19_listRule19Section7_3_2_substF PowerCalc.real PowerAlg.real

theorem rule19_listRule19Section7_3_2_fractional_complex : CRule.HoldsF rule19_listRule19Section7_3_2 .complex :=
  rule19_listRule19Section7_3_2_substF PowerCalc.complex PowerAlg.complex

theorem rule19_listRule19_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule19_listRule19.x rule19_listRule19.conditions rule19_listRule19.body rule19_listRule19.result
      rule19_listRule19.integrals rule19_listRule19.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule19_listRule19.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .linear_self)))
    (.var rfl) (by decide))

theorem rule19_listRule19_fractional_real : CRule.HoldsF rule19_listRule19 .real :=
  rule19_listRule19_substF PowerCalc.real PowerAlg.real

theorem rule19_listRule19_fractional_complex : CRule.HoldsF rule19_listRule19 .complex :=
  rule19_listRule19_substF PowerCalc.complex PowerAlg.complex

theorem rule20_listRule20Section7_3_2_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule20_listRule20Section7_3_2.x rule20_listRule20Section7_3_2.conditions rule20_listRule20Section7_3_2.body rule20_listRule20Section7_3_2.result
      rule20_listRule20Section7_3_2.integrals rule20_listRule20Section7_3_2.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule20_listRule20Section7_3_2.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .linear_self (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule20_listRule20Section7_3_2_fractional_real : CRule.HoldsF rule20_listRule20Section7_3_2 .real :=
  rule20_listRule20Section7_3_2_substF PowerCalc.real PowerAlg.real

theorem rule20_listRule20Section7_3_2_fractional_complex : CRule.HoldsF rule20_listRule20Section7_3_2 .complex :=
  rule20_listRule20Section7_3_2_substF PowerCalc.complex PowerAlg.complex

theorem rule20_listRule20_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule20_listRule20.x rule20_listRule20.conditions rule20_listRule20.body rule20_listRule20.result
      rule20_listRule20.integrals rule20_listRule20.substs :=
  antiderivSubstHoldsF_affine K "c" "d" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear K hb) (.var rfl) (by decide)) (.pow
    (.quadratic K hb (by simp [DefinedF]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalF, show rule20_listRule20.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .linear_self (.int _) (by decide))))) (.var rfl) (by decide))

theorem rule20_listRule20_fractional_real : CRule.HoldsF rule20_listRule20 .real :=
  rule20_listRule20_substF PowerCalc.real PowerAlg.real

theorem rule20_listRule20_fractional_complex : CRule.HoldsF rule20_listRule20 .complex :=
  rule20_listRule20_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S7_3_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_real : OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2, OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_fractional_complex : OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2, OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_fractional_real : OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2, OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_real : OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2, OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_real : OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2, OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule5_b_fractional_complex : OSR.Rubi.S7_3_5.rule5_b.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule5_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule5_b, OSR.Rubi.S7_3_5.rule5_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule5_bNondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule5_b_fractional_real : OSR.Rubi.S7_3_5.rule5_b.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule5_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule5_b, OSR.Rubi.S7_3_5.rule5_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule5_bNondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule5_b_real : OSR.Rubi.S7_3_5.rule5_b.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule5_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule5_b, OSR.Rubi.S7_3_5.rule5_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule5_bNondegenerate_real

theorem OSR.Rubi.S7_3_5.rule6_b_fractional_complex : OSR.Rubi.S7_3_5.rule6_b.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule6_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule6_b, OSR.Rubi.S7_3_5.rule6_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule6_bNondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule6_b_fractional_real : OSR.Rubi.S7_3_5.rule6_b.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule6_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule6_b, OSR.Rubi.S7_3_5.rule6_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule6_bNondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule6_b_real : OSR.Rubi.S7_3_5.rule6_b.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule6_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule6_b, OSR.Rubi.S7_3_5.rule6_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule6_bNondegenerate_real

theorem OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_real : OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2, OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_real : OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2, OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_complex : OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_complex

theorem OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_fractional_complex : OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_fractional_real : OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_real : OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule1_listRule1_real : OSR.Rubi.S7_3_5.rule1_listRule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule1_listRule1, OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule1_listRule1Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule10_listRule10_fractional_complex : OSR.Rubi.S7_3_5.rule10_listRule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule10_listRule10, OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule10_listRule10_fractional_real : OSR.Rubi.S7_3_5.rule10_listRule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule10_listRule10, OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule10_listRule10_real : OSR.Rubi.S7_3_5.rule10_listRule10.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule10_listRule10, OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule10_listRule10Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule2_listRule2_real : OSR.Rubi.S7_3_5.rule2_listRule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule2_listRule2, OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule2_listRule2Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule5_fractional_complex : OSR.Rubi.S7_3_5.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule5_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule5, OSR.Rubi.S7_3_5.rule5_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule5_bNondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule5_fractional_real : OSR.Rubi.S7_3_5.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule5_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule5, OSR.Rubi.S7_3_5.rule5_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule5_bNondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule5_real : OSR.Rubi.S7_3_5.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule5_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule5, OSR.Rubi.S7_3_5.rule5_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule5_bNondegenerate_real

theorem OSR.Rubi.S7_3_5.rule6_fractional_complex : OSR.Rubi.S7_3_5.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule6_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule6, OSR.Rubi.S7_3_5.rule6_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule6_bNondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule6_fractional_real : OSR.Rubi.S7_3_5.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule6_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule6, OSR.Rubi.S7_3_5.rule6_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule6_bNondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule6_real : OSR.Rubi.S7_3_5.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule6_bNondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule6, OSR.Rubi.S7_3_5.rule6_bNondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule6_bNondegenerate_real

theorem OSR.Rubi.S7_3_5.rule7_listRule7_real : OSR.Rubi.S7_3_5.rule7_listRule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_5.rule7_listRule7, OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule7_listRule7])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule7_listRule7])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_5.rule7_listRule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_5.rule7_listRule7Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule8_listRule8_real : OSR.Rubi.S7_3_5.rule8_listRule8.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_nondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S7_3_5.rule8_listRule8, OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule8_listRule8])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S7_3_5.rule8_listRule8])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S7_3_5.rule8_listRule8])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S7_3_5.rule8_listRule8Section7_3_2_nondegenerate_real

theorem OSR.Rubi.S7_3_5.rule9_listRule9_complex : OSR.Rubi.S7_3_5.rule9_listRule9.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_complex

theorem OSR.Rubi.S7_3_5.rule9_listRule9_fractional_complex : OSR.Rubi.S7_3_5.rule9_listRule9.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_fractional_complex

theorem OSR.Rubi.S7_3_5.rule9_listRule9_fractional_real : OSR.Rubi.S7_3_5.rule9_listRule9.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_fractional_real

theorem OSR.Rubi.S7_3_5.rule9_listRule9_real : OSR.Rubi.S7_3_5.rule9_listRule9.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate) rfl []
    (by simp [OSR.Rubi.S7_3_5.rule9_listRule9, OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate]) (by simp)
    OSR.Rubi.S7_3_5.rule9_listRule9Section7_3_2_nondegenerate_real
