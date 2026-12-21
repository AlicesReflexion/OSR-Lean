module

public import OSR.IntegrationNum1.Provenance
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem integrationRec318_twice (x : 𝕜) (n : ℤ) : x^(2*n) = (x^n)^2 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

theorem integrationRec318_thrice (x : 𝕜) (n : ℤ) : x^(3*n) = (x^n)^3 := by
  rw [mul_comm, zpow_mul]
  exact zpow_natCast _ _

end

end OSR.Toolkit
