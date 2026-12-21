module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_3_1.Stated
public import OSR.Rubi.C1.S1_1_3_7.Stated
public import OSR.Rubi.C1.S1_1_3_8.Stated
public import OSR.Rubi.C1.S1_2_2_3.Stated
public import OSR.Rubi.C1.S1_2_3_1.Stated
public import OSR.Rubi.C1.S1_2_3_6.Stated
public import OSR.Rubi.C1.S1_3_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_1_3_1.rule1 _root_.OSR.Rubi.S1_2_2_3.listRule7
  _root_.OSR.Rubi.S1_2_2_3.listRule8
  _root_.OSR.Rubi.S1_2_3_1.rule5 _root_.OSR.Rubi.S1_1_3_7.rule50 _root_.OSR.Rubi.S1_1_3_7.rule51
  _root_.OSR.Rubi.S1_3_1.rule12 _root_.OSR.Rubi.S1_1_3_8.rule32 _root_.OSR.Rubi.S1_1_3_8.rule33
  _root_.OSR.Rubi.S1_2_3_6.rule3 _root_.OSR.Rubi.S1_2_3_6.rule4
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The square of `x^n`. -/
theorem section1_1_3_1_double {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := combine x n n 1 h h
  rwa [zpow_one, ← sq, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this

omit [CharZero 𝕜] in
/-- A trinomial base `a + b v^n + c v^(2 n)`. -/
theorem section1_1_3_1_hasDerivAt_trinomial {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n t p : 𝕜} (hn : P.powDefined t n) (h2 : P.powDefined t (2 * n))
    (h : P.powDefined (a + b * P.pow t n + c * P.pow t (2 * n)) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow v n + c * P.pow v (2 * n)) p)
      (p * P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p *
        (b * (n * P.pow t n / t) + c * (2 * n * P.pow t (2 * n) / t)) /
          (a + b * P.pow t n + c * P.pow t (2 * n))) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) h
    ((((K.hasDerivAt_var hn).const_mul b).const_add a).add ((K.hasDerivAt_var h2).const_mul c))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.3.1 #35 -/
def r1131c35 : CRule where
  id := "integration.release4173_1_1_3_1_r35"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "p")]
  priority := 200996
  description := "Rubi 4.17.3.0 1.1.3.1 #35"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#35"

end

end OSR.Toolkit
