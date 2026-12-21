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

theorem noInt_2_3 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (2 * 3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((2 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem section1StatedLinear_noInt_3_2 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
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

theorem noInt_3_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_3 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_5_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (5 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((5 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_6 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_7_6 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (7 * 6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((7 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

end

end OSR.Toolkit
