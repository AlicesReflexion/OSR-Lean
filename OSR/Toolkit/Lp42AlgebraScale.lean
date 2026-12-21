module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp42OddWeight
public import OSR.Handoff.Lp42SquareSubstitution
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

abbrev scaleGuard := Cond.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem lp42AlgebraScale_factor (b t w : K) (j p : ℤ) (good : b≠0 ∨ j=0) (avoid : 2*j+1<0 → t≠0) :
  (2*b^j)⁻¹ * (((b*t^2)^(p+j)*w)*(2*t)) = t^(2*j+1) * (b*t^2)^p * w := by
  rcases good with b0|rfl
  · by_cases nt : t=0
    · have h : 0<2*j+1 := by
        by_contra! h
        exact avoid (by omega) nt
      rw [nt,zero_zpow _ (by omega : 2*j+1≠0)];ring
    · have bt := mul_ne_zero b0 (pow_ne_zero 2 nt)
      rw [zpow_add₀ bt, mul_zpow b (t^2) j, ←Lp42SquareSubstitution.weight j t avoid]
      field_simp [zpow_ne_zero j b0]
  · simp
    ring

end

end OSR.Toolkit
