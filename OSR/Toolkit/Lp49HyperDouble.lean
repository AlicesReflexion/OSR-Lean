module

public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- Integer powers preserve the double-angle identity, including at a zero
of either factor for the nonnegative exponents admitted by the source. -/
theorem double_power (S C D : K) (n : ℤ) (angle : D=2*S*C)
    (hs : n<0 → S≠0) (hc : n<0 → C≠0) :
    (n<0 → D≠0) ∧ S^n*C^n=((2:K)^n)⁻¹*D^n := by
  subst D
  refine ⟨fun neg => mul_ne_zero (mul_ne_zero two_ne_zero (hs neg)) (hc neg),?_⟩
  rw [mul_zpow,mul_zpow]
  field_simp [zpow_ne_zero n (two_ne_zero : (2:K)≠0)]

end

end OSR.Toolkit
