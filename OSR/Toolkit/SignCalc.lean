module

public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SquareRootCalc

@[expose] public section
noncomputable section

/-! Signs, for both domains: `SignCalc` collects what the proofs use about the order of an interpretation (over ℂ, that of the real numbers). -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The constants and the signs these rules use beside the laws of `FunCalc`. -/
structure SignCalc (I : Interp 𝕜) : Prop where
  sin_neg : ∀ u, I.sin (-u) = -I.sin u
  cos_neg : ∀ u, I.cos (-u) = I.cos u
  pi_ne : I.pi ≠ 0
  rootPi : I.rootDefined I.pi 2
  rootPi_ne : I.root I.pi 2 ≠ 0
  rootPi_sq : I.root I.pi 2 ^ 2 = I.pi
  lt_int : ∀ j k : ℤ, I.lt (j : 𝕜) (k : 𝕜) ↔ j < k

theorem SignCalc.real (E : Ext ℝ) : SignCalc (Interp.real.withExt E) where
  sin_neg := Real.sin_neg
  cos_neg := Real.cos_neg
  pi_ne := Real.pi_ne_zero
  rootPi := ((RootCalc.real E).pos _ Real.pi_pos).1
  rootPi_ne := (RootCalc.real E).pi_ne
  rootPi_sq := (RootCalc.real E).sq _ ((RootCalc.real E).pos _ Real.pi_pos).1
  lt_int _ _ := Int.cast_lt

theorem SignCalc.complex (E : Ext ℂ) : SignCalc (Interp.complex.withExt E) := by
  have h : (Interp.complex.withExt E).rootDefined (Interp.complex.withExt E).pi 2 :=
    ((RootCalc.complex E).pos (Real.pi : ℂ) ⟨by simp, by simp, by simpa using Real.pi_pos⟩).1
  exact ⟨Complex.sin_neg, Complex.cos_neg, Complex.ofReal_ne_zero.2 Real.pi_ne_zero, h,
    (RootCalc.complex E).pi_ne, (RootCalc.complex E).sq _ h, fun j k => by
      simp [Interp.withExt, Interp.complex]⟩

/-- `j < m` at `m = k` contradicts `k ≤ j`. -/
theorem SignCalc.ne_of_gt (S : SignCalc I) {m : 𝕜} (j k : ℤ) (h : I.lt (j : 𝕜) m) (hk : k ≤ j) :
    m ≠ k := fun e => absurd ((S.lt_int j k).1 (e ▸ h)) (not_lt.2 hk)

/-- `m < j` at `m = k` contradicts `j ≤ k`. -/
theorem SignCalc.ne_of_lt (S : SignCalc I) {m : 𝕜} (j k : ℤ) (h : I.lt m (j : 𝕜)) (hk : j ≤ k) :
    m ≠ k := fun e => absurd ((S.lt_int k j).1 (e ▸ h)) (not_lt.2 hk)

theorem SignCalc.add_one_ne (S : SignCalc I) {m : 𝕜}
    (h : I.lt 0 m ∨ I.lt 1 m ∨ I.lt m (-1) ∨ I.lt m (-2)) : m + 1 ≠ 0 := fun e => by
  have e : m = ((-1 : ℤ) : 𝕜) := by push_cast; exact eq_neg_of_add_eq_zero_left e
  rcases h with h | h | h | h
  · exact S.ne_of_gt 0 (-1) (by simpa using h) (by simp) e
  · exact S.ne_of_gt 1 (-1) (by simpa using h) (by simp) e
  · exact S.ne_of_lt (-1) (-1) (by simpa using h) (by simp) e
  · exact S.ne_of_lt (-2) (-1) (by simpa using h) (by simp) e

theorem SignCalc.add_two_ne (S : SignCalc I) {m : 𝕜} (h : I.lt m (-2)) : m + 2 ≠ 0 := fun e =>
  S.ne_of_lt (-2) (-2) (by simpa using h) le_rfl
    (by push_cast; exact eq_neg_of_add_eq_zero_left e)

/-- The order conditions of the rules for `x^m erf(b x)²` leave out `m = -1`. -/
theorem SignCalc.add_one_ne' (S : SignCalc I) {m : 𝕜}
    (h : I.lt 0 m ∨ I.lt ((m + 1) * 2⁻¹) 0) : m + 1 ≠ 0 := fun e => by
  rcases h with h | h
  · exact S.add_one_ne (.inl h) e
  · rw [e, zero_mul] at h
    exact lt_irrefl _ ((S.lt_int 0 0).1 (by simpa using h))

end

end OSR.Toolkit
