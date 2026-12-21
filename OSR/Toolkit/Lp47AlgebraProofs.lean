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
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem affine_ratio {F : Type*} [Field F] {a b c d e y : F}
    (rel : b*c+ -(a*d) = 0) (hd : d≠0) (den : c+d*y≠0) :
    e*(a+b*y)*(c+d*y)⁻¹ = b*e*d⁻¹ := by
  apply (mul_right_injective₀ (mul_ne_zero hd den))
  calc
    d*(c+d*y)*(e*(a+b*y)*(c+d*y)⁻¹) = e*(a*d+b*d*y) := by
      field_simp [den]
    _ = e*(b*c+b*d*y) := by rw [show a*d=b*c by linear_combination -rel]
    _ = d*(c+d*y)*(b*e*d⁻¹) := by field_simp [hd]

def _root_.OSR.Handoff.Lp47AlgebraProofs.Helpers.multiplier : Expr := .pow (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
  (.pow (.var "d") (.int (-1)))) (.var "p")

end

end OSR.Toolkit
