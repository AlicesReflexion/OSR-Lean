module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.Interp
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem section4_5StatedMore_noInt_3_2 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 2⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

end

end OSR.Toolkit
