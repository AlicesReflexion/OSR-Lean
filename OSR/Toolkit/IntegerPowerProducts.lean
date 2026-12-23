module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! Integer powers of a product: moving a factor out of the power, and canceling it. -/

namespace OSR.Rubi.S1_1_2_8

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem extract (W Q L R : ℝ) (p q : ℤ) (fac : Q = L*R)
    (dq : q<0 → L≠0) (dp : p<0 → Q≠0) :
    (p+q<0 → L≠0) ∧ (p<0 → R≠0) ∧ W*L^q*Q^p=W*L^(p+q)*R^p := by
  have parts (h : p<0) : L≠0 ∧ R≠0 := by
    have hh := dp h
    rw [fac] at hh
    exact ⟨left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩
  obtain ⟨h,v⟩ := sumlaw L p q (fun k => (parts k).1) dq
  refine ⟨h,fun k => (parts k).2,?_⟩
  rw [fac,mul_zpow,v]
  ring

theorem remove (W Q L R : ℝ) (p : ℤ) (hp : 0 < p) (den : L≠0) (fac : Q = L*R) :
    W*Q^p*L⁻¹ = W*R*Q^(p-1) := by
  obtain ⟨_,v⟩ := sumlaw Q (p-1) 1 (by omega) (by omega)
  rw [sub_add_cancel,zpow_one] at v
  calc W*Q^p*L⁻¹ = W*(Q^(p-1)*(L*R))*L⁻¹ := by rw [←fac];nth_rw 1 [v]
       _ = W*R*Q^(p-1) := by field_simp

end

end OSR.Rubi.S1_1_2_8
