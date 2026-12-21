module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

abbrev _root_.OSR.Handoff.Lp55AngleProofs.Helpers.coeff := Expr.pow (.var "d") (.var "p")

omit [CharZero K] in
theorem lp55AngleProofs_factor (A D U V : K) (j : ℤ) (e : A=D*U/V) (adm : j<0 → A≠0) :
    (j<0 → D≠0 ∧ U≠0) ∧ A^j=D^j*U^j*(V^j)⁻¹ := by
  constructor
  · intro hn
    constructor <;> intro eq <;> apply adm hn <;> simp [e,eq]
  · rw [e,div_zpow,mul_zpow,div_eq_mul_inv]

end

end OSR.Toolkit
