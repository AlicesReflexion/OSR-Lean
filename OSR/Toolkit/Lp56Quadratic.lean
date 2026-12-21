module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Toolkit.LocalSimp.Lp56Quadratic
public import OSR.Toolkit.Lp40HyperIdentities
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp56Quadratic_two _root_.OSR.Toolkit.lp56Quadratic_mone
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

abbrev lp56Quadratic_coeff := Expr.pow (.var "c") (.var "p")

theorem lp56Quadratic_factor (a c d x n : ℝ) (k j : ℤ)
    (rel : a^2*c+d=0) (hn : n*2⁻¹=(j:ℝ)) (hz : -1<a*x ∧ a*x<1) :
    (c+d*x^2)^k * Real.exp (n*Real.artanh (a*x)) =
      c^k * ((1+ -a*x)^(k-j) * (1+a*x)^(k+j)) := by
  have hp : 1+a*x ≠ 0 := by linarith [hz.1]
  have hm : 1+ -a*x ≠ 0 := by rw [neg_mul]; linarith [hz.2]
  have fac : c+d*x^2 = c * (1+ -a*x) * (1+a*x) := by
    linear_combination x^2 * rel
  rw [fac, mul_zpow, mul_zpow, evenExpArtanh hn hz.1 hz.2,
    zpow_sub₀ hm, zpow_add₀ hp]
  simp only [neg_mul, sub_eq_add_neg, div_eq_mul_inv]
  ring

end

end OSR.Toolkit
