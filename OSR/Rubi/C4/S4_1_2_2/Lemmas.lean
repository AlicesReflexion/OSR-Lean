module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.RecLin
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Section 4.1.2.2: changing the signs in a rule with two residual integrals -/

namespace OSR.Rubi.S4_1_2_2

section
open OSR OSR.Calculus Filter Topology

theorem neg_pair {I : Interp ℝ} {cs : List Cond} {F H1 H2 A B : Expr}
    (h : AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul A (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) B) (.var "I2")))
      [("I1",H1),("I2",H2)]) :
    AntiderivRecHolds I "x" cs F
      (.app2 .add (.app2 .mul A (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul B (.var "I2"))))
      [("I1",H1),("I2",H2)] := by
  intro env guards t source
  obtain ⟨dom,der⟩ := h env guards t source
  refine ⟨dom,fun Φ hΦ => ?_⟩
  simpa only [Defined, eval, true_and, and_assoc, mul_assoc] using der Φ hΦ

end

end OSR.Rubi.S4_1_2_2
