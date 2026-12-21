module

public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem proportionalPower (a b c d y : 𝕜) (p q : ℤ) (hb : b ≠ 0) (h : b*c = a*d)
    (ha : a+b*y ≠ 0) : (a+b*y)^p * (c+d*y)^q = (d*b⁻¹)^q * (a+b*y)^(p+q) := by
  have eq : c + d*y = d*b⁻¹*(a+b*y) := by
    field_simp
    linear_combination h
  rw [eq, mul_zpow, zpow_add₀ ha]
  ring

end

end OSR.Toolkit
