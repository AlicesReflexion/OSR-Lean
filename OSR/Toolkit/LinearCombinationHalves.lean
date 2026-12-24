module

public import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-! # Powers with half the exponent, and factors of binomials

Where `x ^ n` is defined and `n` is not an integer, every power of `x` is defined; so `x ^ (n/2)` is
defined if `n/2` is an integer or `n` is none.  The other lemmas factor `a + b u²` and `a + b u³` with
constants `r` and `s` for which `r/s` is a root of `±a/b`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `x ^ (n/2)` and its square `x ^ n`, if `n/2` is an integer or `n` is none. -/
theorem PolyLaws.half [CharZero 𝕜] (L : PolyLaws I P) {u n h : 𝕜} (hn : P.powDefined u n)
    (hh : h * 2 = n) (hk : (∃ k : ℤ, h = k) ∨ ¬∃ k : ℤ, n = k) :
    P.powDefined u h ∧ P.pow u n = P.pow u h ^ 2 := by
  have h1 : P.powDefined u h := by
    rcases hk with ⟨k, rfl⟩ | hk
    · exact L.pow.int_defined u k (L.pow.ne_zero _ _ hn)
    · exact L.pow_of_nonint u n h hk hn
  have h2 := (L.alg.mul_int u h 2 h1).2
  exact ⟨h1, by rw [← hh]; exact_mod_cast h2⟩

section
variable {a b r s u : 𝕜}

/-- `b r² = -a s²` with `r ≠ 0`. -/
theorem binomial_square (h : b * r ^ 2 = -1 * a * s ^ 2) (hr : r ≠ 0) (h0 : a + b * u ^ 2 ≠ 0) :
    a ≠ 0 ∧ r + s * u ≠ 0 ∧ r + -1 * s * u ≠ 0 ∧
      (a + b * u ^ 2)⁻¹ = r ^ 2 * (a * (r + s * u) * (r + -1 * s * u))⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    have : b = 0 := by simpa [hr] using h
    exact h0 (by simp [this])
  have key : a * (r + s * u) * (r + -1 * s * u) = r ^ 2 * (a + b * u ^ 2) := by
    linear_combination -u ^ 2 * h
  have h1 := key ▸ mul_ne_zero (pow_ne_zero 2 hr) h0
  refine ⟨ha, right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1, ?_⟩
  rw [key]
  field_simp

/-- `b r² = -a s²` with `s ≠ 0`. -/
theorem binomial_square' (h : b * r ^ 2 = -1 * a * s ^ 2) (hs : s ≠ 0) (h0 : a + b * u ^ 2 ≠ 0) :
    b ≠ 0 ∧ r + s * u ≠ 0 ∧ r + -1 * s * u ≠ 0 ∧
      (a + b * u ^ 2)⁻¹ = -s ^ 2 * (b * (r + s * u) * (r + -1 * s * u))⁻¹ := by
  have hb : b ≠ 0 := by
    rintro rfl
    have : a = 0 := by simpa [hs] using h
    exact h0 (by simp [this])
  have key : b * (r + s * u) * (r + -1 * s * u) = -s ^ 2 * (a + b * u ^ 2) := by
    linear_combination h
  have h1 := key ▸ mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hs)) h0
  refine ⟨hb, right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1, ?_⟩
  rw [key]
  field_simp

/-- `b r³ = a s³` with `r ≠ 0`. -/
theorem binomial_cube (h : b * r ^ 3 = a * s ^ 3) (hr : r ≠ 0) (h0 : a + b * u ^ 3 ≠ 0) :
    a ≠ 0 ∧ r + s * u ≠ 0 ∧ r ^ 2 + -1 * r * s * u + s ^ 2 * u ^ 2 ≠ 0 ∧
      (a + b * u ^ 3)⁻¹ =
        r ^ 3 * (a * (r + s * u) * (r ^ 2 + -1 * r * s * u + s ^ 2 * u ^ 2))⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    have : b = 0 := by simpa [hr] using h
    exact h0 (by simp [this])
  have key : a * (r + s * u) * (r ^ 2 + -1 * r * s * u + s ^ 2 * u ^ 2) =
      r ^ 3 * (a + b * u ^ 3) := by linear_combination -u ^ 3 * h
  have h1 := key ▸ mul_ne_zero (pow_ne_zero 3 hr) h0
  refine ⟨ha, right_ne_zero_of_mul (left_ne_zero_of_mul h1), right_ne_zero_of_mul h1, ?_⟩
  rw [key]
  field_simp

/-- `b r³ = -a s³` with `r ≠ 0`. -/
theorem binomial_cube_neg (h : b * r ^ 3 = -1 * a * s ^ 3) (hr : r ≠ 0) (h0 : a + b * u ^ 3 ≠ 0) :
    a ≠ 0 ∧ r + -1 * s * u ≠ 0 ∧ r ^ 2 + r * s * u + s ^ 2 * u ^ 2 ≠ 0 ∧
      (a + b * u ^ 3)⁻¹ =
        r ^ 3 * (a * (r + -1 * s * u) * (r ^ 2 + r * s * u + s ^ 2 * u ^ 2))⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := binomial_cube (s := -1 * s) (by linear_combination h) hr h0
  have e : r ^ 2 + -1 * r * (-1 * s) * u + (-1 * s) ^ 2 * u ^ 2 =
    r ^ 2 + r * s * u + s ^ 2 * u ^ 2 := by ring
  rw [e] at h3 h4
  exact ⟨h1, h2, h3, h4⟩

end

end OSR.Toolkit
