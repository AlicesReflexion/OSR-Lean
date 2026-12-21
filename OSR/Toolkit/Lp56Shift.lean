module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Toolkit.LocalSimp.Lp56Shift
public import OSR.Toolkit.Lp56ShiftRules
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp56Shift_two _root_.OSR.Toolkit.lp56Shift_mone
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

abbrev lp56Shift_coeff := Expr.pow (.app2 .mul (.var "c") (.pow constantDenom (.int (-1)))) (.var "p")

theorem powerFactor (P D M U : ℝ) (k : ℤ)
    (fac : k=0 ∨ P=D*M*U) (dom : k<0 → P≠0) :
    (k<0 → D≠0) ∧ P^k=D^k*M^k*U^k := by
  rcases fac with rfl|e
  · simp
  · constructor
    · intro hk hd
      exact dom hk (by simp [e,hd])
    · rw [e,mul_zpow,mul_zpow]

end

end OSR.Toolkit
