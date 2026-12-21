module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec_toInt?_zero (I : Interp 𝕜) : I.toInt? (0 : 𝕜) = some 0 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec_toInt?_two (I : Interp 𝕜) : I.toInt? (2 : 𝕜) = some 2 :=
  (I.toInt?_eq _ _).2 (by simp)

theorem integrationRec_toInt?_neg_one (I : Interp 𝕜) : I.toInt? (-1 : 𝕜) = some (-1) :=
  (I.toInt?_eq _ _).2 (by simp)

/-- A linear antiderivative `w ↦ w * C` for refutations with two residual
integrals. -/
theorem integrationRec_two_linear (C1 C2 t : 𝕜) :
    HasDerivAt ((fun h w => if h = "I1" then w * C1 else w * C2) "I1") C1 t ∧
      HasDerivAt ((fun h w => if h = "I1" then w * C1 else w * C2) "I2") C2 t := by
  exact ⟨by simpa using hasDerivAt_mul_const C1, by simpa using hasDerivAt_mul_const C2⟩

theorem toInt?_one' (I : Interp 𝕜) : I.toInt? (1 : 𝕜) = some 1 :=
  (I.toInt?_eq _ _).2 (by simp)

end

end OSR.Toolkit
