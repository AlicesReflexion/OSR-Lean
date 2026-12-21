module

public import OSR.Calculus
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Toolkit.Lp40HyperIdentities
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

theorem negInt : intValue? (-1:ℝ) = some (-1) := (intValue?_eq ..).2 (by norm_num)

theorem atanh_core (a b c x n : ℝ) (j : ℤ) (hj : n * 2⁻¹ = (j:ℝ))
    (hz : -1 < c*(a+b*x) ∧ c*(a+b*x) < 1) :
    1+a*c+b*c*x ≠ 0 ∧ 1+-a*c+ -b*c*x ≠ 0 ∧
    Real.exp (n*Real.artanh (c*(a+b*x))) =
      (1+a*c+b*c*x)^j * ((1+-a*c+ -b*c*x)^j)⁻¹ := by
  have hp : 1+a*c+b*c*x = 1+c*(a+b*x) := by ring
  have hm : 1+-a*c+ -b*c*x = 1-c*(a+b*x) := by ring
  rw [hp,hm]
  exact ⟨by linarith [hz.1],by linarith [hz.2],evenExpArtanh hj hz.1 hz.2⟩

end

end OSR.Toolkit
