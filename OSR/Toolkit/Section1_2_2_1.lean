module

public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_2_1.rule30 _root_.OSR.Rubi.S1_2_2_1.rule3 _root_.OSR.Rubi.S1_2_2_1.rule10
  _root_.OSR.Rubi.S1_2_2_1.rule11
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The positive constants of #18. -/
theorem section1_2_2_1_real_signs (a d s : ℝ) (ha : Interp.real.lt 0 a) (hd : Interp.real.lt d 0)
    (hs : Interp.real.lt 0 s) : Interp.real.lt 0 (a ^ 2) ∧ Interp.real.lt 0 (-(d * s⁻¹)) ∧
      a ≠ 0 ∧ d ≠ 0 ∧ s ≠ 0 := by
  simp only [Interp.real] at *
  exact ⟨by positivity, neg_pos.2 (mul_neg_of_neg_of_pos hd (inv_pos.2 hs)), ha.ne', hd.ne, hs.ne'⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_2_2_1.rule30 _root_.OSR.Rubi.S1_2_2_1.rule3 _root_.OSR.Rubi.S1_2_2_1.rule10
  _root_.OSR.Rubi.S1_2_2_1.rule11
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- The square of `x^n`. -/
theorem section1_2_2_1_double {I : Interp 𝕜} {P : PowerExt I}
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := combine x n n 1 h h
  rwa [zpow_one, ← sq, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.2.2.1 #2 -/
def r1221c2 : CRule where
  id := "integration.release4173_1_2_2_1_r2"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "c") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "n", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "p") (.int 1)]
  priority := 202174
  description := "Rubi 4.17.3.0 1.2.2.1 #2"
  provenance := release "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#2"

end

end OSR.Toolkit
