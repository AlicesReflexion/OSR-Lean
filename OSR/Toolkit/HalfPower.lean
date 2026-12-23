module

public import OSR.Toolkit.PowerSplit

@[expose] public section

/-!
# The power `x ^ (n/2)` beside `x ^ n`

Several rules factor a polynomial in `x ^ n` into two factors with `x ^ (n/2)`. That power has a
value wherever `x ^ n` has one if `n` is not an integer or `n/2` is an integer
(`Laws.half_exponent`). For an odd integer `n` it has none over `ℝ` at a negative `x`, but a further
factor `x ^ m` whose exponent is not an integer excludes such `x` (`Laws.half_exponent_of`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `x ^ n` is the square of `x ^ (n/2)`. -/
theorem Laws.half_sq (L : Laws I P) {x n : 𝕜} (hd : P.powDefined x (n * 2⁻¹)) :
    P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
  have h2 := (L.alg.mul_int x (n * 2⁻¹) 2 hd).2
  rw [Int.cast_ofNat, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one] at h2
  exact_mod_cast h2

theorem Laws.half_exponent (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) {x n : 𝕜}
    (h : P.powDefined x n) (hn : (¬∃ k : ℤ, n = k) ∨ ∃ k : ℤ, n * 2⁻¹ = k) :
    P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
  have hx := L.pow.ne_zero _ _ h
  have hd : P.powDefined x (n * 2⁻¹) := by
    rcases hn with hn | ⟨k, hk⟩
    · exact L.root_pow _ _ (H _ _ h hn) hx
    · rw [hk]
      exact L.pow.int_defined _ _ hx
  exact ⟨hd, L.half_sq hd⟩

/-- The same beside a factor `x ^ m`. -/
theorem Laws.half_exponent_of (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) {x m n : 𝕜}
    (h : P.powDefined x n) (hm : P.powDefined x m)
    (hn : ((¬∃ k : ℤ, n = k) ∨ ∃ k : ℤ, n * 2⁻¹ = k) ∨ ¬∃ k : ℤ, m = k) :
    P.powDefined x (n * 2⁻¹) ∧ P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := by
  rcases hn with hn | hn
  · exact L.half_exponent H h hn
  · have hd := L.root_pow _ (n * 2⁻¹) (H _ _ hm hn) (L.pow.ne_zero _ _ h)
    exact ⟨hd, L.half_sq hd⟩

end OSR.Toolkit
