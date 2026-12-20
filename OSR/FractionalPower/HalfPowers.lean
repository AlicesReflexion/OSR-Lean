module

public import OSR.FractionalPower.Functions

@[expose] public section

/-! # Half-integer powers as powers of the square root, for both domains

`u ^ (3/2)` and `u ^ (5/2)` are the third and fifth powers of the principal square root of `u`,
and they are defined exactly where that square root is defined and `u` is not zero. -/

namespace OSR.FractionalPower

open OSR OSR.Calculus

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The powers `3/2` and `5/2` in terms of the square root. -/
structure HalfPow (I : Interp 𝕜) (P : PowerExt I) : Prop where
  pow_three : ∀ u, P.pow u (3 * 2⁻¹) = I.root u 2 ^ 3
  pow_five : ∀ u, P.pow u (5 * 2⁻¹) = I.root u 2 ^ 5
  def_three : ∀ u, P.powDefined u (3 * 2⁻¹) ↔
    I.rootDefined u 2 ∧ (¬u = 0 ∨ P.powDefined u (-1))
  def_five : ∀ u, P.powDefined u (5 * 2⁻¹) ↔
    I.rootDefined u 2 ∧ (¬u = 0 ∨ P.powDefined u (-1))

private theorem real_pow (u : ℝ) (n : ℕ) (hn : n ≠ 0) (h : Real.cos (n * 2⁻¹ * Real.pi) = 0) :
    u ^ ((n : ℝ) * 2⁻¹) = Real.sqrt u ^ n := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.rpow_def_of_neg hu, h, Real.sqrt_eq_zero_of_nonpos hu.le, zero_pow hn, mul_zero]
  · rw [Real.sqrt_zero, zero_pow hn, Real.zero_rpow (by positivity)]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    congr 1
    ring

private theorem not_half (k : ℤ) {n : ℤ} (hn : n % 2 = 1) (h : (n : ℝ) * 2⁻¹ = k) : False := by
  have h1 : (n : ℝ) = ((2 * k : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : n = 2 * k := by exact_mod_cast h1
  omega

private theorem not_half_complex (k : ℤ) {n : ℤ} (hn : n % 2 = 1) (h : (n : ℂ) * 2⁻¹ = k) :
    False :=
  not_half k hn (by simpa using congrArg Complex.re h)

private theorem real_def (u : ℝ) {n : ℤ} (hn : n % 2 = 1) :
    PowerExt.real.powDefined u ((n : ℝ) * 2⁻¹) ↔
      Interp.real.rootDefined u 2 ∧ (¬u = 0 ∨ PowerExt.real.powDefined u (-1)) := by
  constructor
  · rintro (h | ⟨-, k, hk⟩)
    · exact ⟨⟨intValue?_eq _ _ |>.2 (by norm_num), h.le⟩, Or.inl h.ne'⟩
    · exact (not_half k hn hk).elim
  · rintro ⟨⟨-, h⟩, h0⟩
    have h1 : u ≠ 0 := h0.elim id fun h => h.elim (fun h => h.ne') And.left
    exact Or.inl (lt_of_le_of_ne h (Ne.symm h1))

private theorem complex_def (u : ℂ) {n : ℤ} (hn : n % 2 = 1) :
    PowerExt.complex.powDefined u ((n : ℂ) * 2⁻¹) ↔
      Interp.complex.rootDefined u 2 ∧ (¬u = 0 ∨ PowerExt.complex.powDefined u (-1)) := by
  constructor
  · rintro (h | ⟨-, k, hk⟩)
    · exact ⟨⟨intValue?_eq _ _ |>.2 (by norm_num), Or.inl h⟩, Or.inl (Complex.slitPlane_ne_zero h)⟩
    · exact (not_half_complex k hn hk).elim
  · rintro ⟨⟨-, h⟩, h0⟩
    have h1 : u ≠ 0 := h0.elim id fun h => h.elim Complex.slitPlane_ne_zero And.left
    exact Or.inl (h.resolve_right h1)

theorem HalfPow.real : HalfPow Interp.real PowerExt.real where
  pow_three u := by
    refine mod_cast real_pow u 3 (by norm_num) ?_
    rw [show ((3 : ℕ) : ℝ) * 2⁻¹ * Real.pi = Real.pi / 2 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  pow_five u := by
    refine mod_cast real_pow u 5 (by norm_num) ?_
    rw [show ((5 : ℕ) : ℝ) * 2⁻¹ * Real.pi = Real.pi / 2 + 2 * Real.pi by push_cast; ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two]
  def_three u := by simpa using real_def u (n := 3) (by norm_num)
  def_five u := by simpa using real_def u (n := 5) (by norm_num)

theorem HalfPow.complex : HalfPow Interp.complex PowerExt.complex where
  pow_three u := by
    change u ^ ((3 : ℂ) * 2⁻¹) = (u ^ (2⁻¹ : ℂ)) ^ 3
    rw [← Complex.cpow_nat_mul]
    norm_num
  pow_five u := by
    change u ^ ((5 : ℂ) * 2⁻¹) = (u ^ (2⁻¹ : ℂ)) ^ 5
    rw [← Complex.cpow_nat_mul]
    norm_num
  def_three u := by simpa using complex_def u (n := 3) (by norm_num)
  def_five u := by simpa using complex_def u (n := 5) (by norm_num)

end OSR.FractionalPower
