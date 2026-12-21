module

public import OSR.Calculus
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

omit [CharZero K] in
theorem powerDerivative (a b c d t : K) (j : ℤ)
    (a0 : a≠0) (rel : a*d=b*c*(2*(j:K)+3))
    (active : j<0 → a+b*t^2≠0) :
    HasDerivAt (fun z => c*z*(a+b*z^2)^(j+1)*a⁻¹) ((a+b*t^2)^j*(c+d*t^2)) t := by
  let Q := a+b*t^2
  have within : Q≠0 ∨ 0≤j+1 := by
    by_cases hj : j<0
    · exact Or.inl (active hj)
    · exact Or.inr (by omega)
  have extend : Q^(j+1)=Q^j*Q := by
    by_cases h : Q=0
    · have nj : 0≤j := by by_contra! hneg; exact active hneg h
      lift j to ℕ using nj
      rw [←Int.natCast_one,←Int.natCast_add,zpow_natCast,zpow_natCast,pow_succ]
    · exact zpow_add_one₀ h j
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have step := (hasDerivAt_zpow (j+1) Q within).comp t quad
  have res := ((((hasDerivAt_id' t).const_mul c).mul step).mul_const a⁻¹)
  apply res.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  change ((c*Q^(j+1)+c*t*((↑j+1)*Q^j*(b*(2*t))))*a⁻¹)=Q^j*(c+d*t^2)
  rw [extend]
  field_simp [a0]
  dsimp [Q]
  linear_combination -(a+b*t^2)^j*t^2*(rel)

end

end OSR.Toolkit
