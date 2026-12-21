module

public import OSR.Calculus
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem previous (x : ℝ) (j : ℤ) (hj : 0<j) : x^j=x^(j-1)*x := by
  by_cases hx : x=0
  · simp [hx,zero_zpow j hj.ne']
  · rw [← zpow_add_one₀ hx]; simp

theorem lp55QuadraticKernels_quadratic {K : Type} [NontriviallyNormedField K] (a b t : K) :
    HasDerivAt (fun z : K => a+b*z^2) (b*(2*t)) t := by
  simpa using (((hasDerivAt_id' t).pow 2).const_mul b).const_add a

theorem affineSlope {K : Type} [NontriviallyNormedField K] [CharZero K] (a b c d t : K) (j : ℤ) (hb : b≠0) (den : 2*(j:K)+3≠0)
    (ok : j<0 → a+b*t^2≠0) (F : K → K) (s : HasDerivAt F ((a+b*t^2)^j) t) :
    HasDerivAt (fun z => d*z*(a+b*z^2)^(j+1)*(b*(2*(j:K)+3))⁻¹ +
      (-1)*((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹*F z))
      ((a+b*t^2)^j*(c+d*t^2)) t := by
  have adm : a+b*t^2≠0 ∨ 0≤j+1 := by by_cases h : j<0; exact Or.inl (ok h); exact Or.inr (by omega)
  have Q := (hasDerivAt_zpow (j+1) _ adm).comp t (lp55QuadraticKernels_quadratic a b t)
  apply (((((hasDerivAt_id' t).const_mul d).mul Q).mul_const (b*(2*(j:K)+3))⁻¹).add
    ((s.const_mul ((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹)).const_mul (-1))).congr_deriv
  have next : (a+b*t^2)^(j+1)=(a+b*t^2)^j*(a+b*t^2) := by
    by_cases hz : a+b*t^2=0
    · have h : 0≤j := by by_contra! h; exact ok h hz
      simp [hz,zero_zpow (j+1) (by omega)]
    · exact zpow_add_one₀ hz _
  reduceSlope [mul_one,Int.add_sub_cancel,Int.cast_add,Int.cast_one,next]
  generalize hZ : 2*(j:K)+3=Z at den ⊢
  field_simp [hb,den]
  rw [← hZ]
  ring

end

end OSR.Toolkit
