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

/-! # Rubi section 4.1.2.2: lemmas (core v2 layout, docs/core-v2.md) -/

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

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem ivm1R : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec268_ivm1C : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem iv2R : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec268_iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)

theorem zsplit {K : Type} [Field K] (X : K) (j : ℤ) (n : ℕ) (h : X ≠ 0 ∨ 0 ≤ j) :
    X ^ (j + n) = X ^ j * X ^ n := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift j to ℕ using h
    rw [show ((j : ℤ) + n) = ((j + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
      pow_add]

end

end OSR.Rubi.S4_1_2_2
