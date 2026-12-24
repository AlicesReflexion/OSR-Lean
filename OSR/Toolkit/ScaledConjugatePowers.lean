module

public import OSR.Toolkit.ConjugatePowers

@[expose] public section

/-! # Powers of a constant multiple of one conjugate factor -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `D^n (D B)^(p - n) Z^(n/2) = (D B)^p A^(n/2)/B^(n/2)` for `Z = A B`, and an integer `n` or `D > 0`. -/
theorem ConjugatePowers.scaled {A B Z : 𝕜} (h : ConjugatePowers P A B Z) (L : Laws I P) (J : PowerIdentities I P)
    {D n p q k : 𝕜} (hn : (∃ j : ℤ, n = j) ∨ I.lt 0 D) (hp : P.powDefined (D * B) p) (hq : q = p + -n) (hk : n = k + k) :
    P.powDefined D n ∧ P.powDefined (D * B) q ∧
      P.pow D n * (P.pow (D * B) q * P.pow Z k) = P.pow (D * B) p * (P.pow A k * (P.pow B k)⁻¹) := by
  have h1 : P.powDefined (D * B) n := by
    rcases hn with ⟨j, rfl⟩ | hn
    · exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ hp)
    · exact J.mul_pos _ _ _ hn (h.right n)
  obtain ⟨h2, h3⟩ := L.alg.mul_base D B n hn h1 (h.right n)
  obtain ⟨h4, h5⟩ := L.alg.add _ _ _ hp (L.dom_neg h1)
  have n1 := L.pow_ne h2
  have n2 := L.pow_ne (h.right k)
  refine ⟨h2, hq ▸ h4, ?_⟩
  rw [hq, h5, L.pow_neg h1, h3, (h.prod k).2]
  have e : P.pow B n = P.pow B k * P.pow B k := by rw [hk, (L.alg.add _ _ _ (h.right k) (h.right k)).2]
  rw [e]
  field_simp

/-- `(t U)^p = t^k U^k` for an integer `p = k`, and `(1/t)^(q + p + 2) = (1/t)^(q + 2)/t^k`. -/
theorem Laws.pow_mul_int (L : Laws I P) {t U p : 𝕜} (hp : ∃ k : ℤ, p = k) (h : P.powDefined (t * U) p) :
    ∃ T : 𝕜, T ≠ 0 ∧ P.powDefined U p ∧ P.pow (t * U) p = T * P.pow U p ∧ ∀ q, P.powDefined t⁻¹ q →
      P.powDefined t⁻¹ (q + p) ∧ P.pow t⁻¹ (q + p) = P.pow t⁻¹ q * T⁻¹ := by
  obtain ⟨k, rfl⟩ := hp
  have n0 := L.pow.ne_zero _ _ h
  have t0 := left_ne_zero_of_mul n0
  refine ⟨t ^ k, zpow_ne_zero _ t0, L.pow.int_defined _ _ (right_ne_zero_of_mul n0), ?_, fun q hq => ⟨?_, ?_⟩⟩
  · rw [L.pow.pow_int, L.pow.pow_int, mul_zpow]
  · exact L.pow.shift_defined _ _ _ hq
  · rw [L.pow.pow_add_int _ _ _ (inv_ne_zero t0), inv_zpow]

/-- Where a power of `1 - z²` has a value, so have the powers of `1 + z` and `1 - z`, over ℝ. -/
theorem split_square_real {E : Ext ℝ} {z p : ℝ} (h : (PowerExt.realWith E).powDefined (1 + -z ^ 2) p) :
    (PowerExt.realWith E).powDefined (1 + z) p ∧ (PowerExt.realWith E).powDefined (1 - z) p := by
  have e : 1 + -z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [e] at h
  rcases h with h | ⟨h0, k⟩
  · rcases mul_pos_iff.1 h with h | h
    · exact ⟨.inl h.1, .inl h.2⟩
    · linarith
  · exact ⟨.inr ⟨left_ne_zero_of_mul h0, k⟩, .inr ⟨right_ne_zero_of_mul h0, k⟩⟩

/-- The same over ℂ. -/
theorem split_square_complex {E : Ext ℂ} {z p : ℂ} (h : (PowerExt.complexWith E).powDefined (1 + -z ^ 2) p) :
    (PowerExt.complexWith E).powDefined (1 + z) p ∧ (PowerExt.complexWith E).powDefined (1 - z) p := by
  have e : 1 + -z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [e] at h
  rcases h with h | ⟨h0, k⟩
  · obtain ⟨h1, h2, -⟩ := slitPlane_conjugate (u := 1 + z) (v := 1 - z) (by ring) h
    exact ⟨.inl h1, .inl h2⟩
  · exact ⟨.inr ⟨left_ne_zero_of_mul h0, k⟩, .inr ⟨right_ne_zero_of_mul h0, k⟩⟩

/-- `(1 + 1/w)^k/(1 - 1/w)^k = (-1)^k (1 + w)^k/(1 - w)^k` for an integer `k`. -/
theorem reciprocal_ratio {F : Type} [Field F] {w : F} (hw : w ≠ 0) (k : ℤ) :
    (-1) ^ k * ((1 + w⁻¹) ^ k * ((1 + -w⁻¹) ^ k)⁻¹) = (1 + w) ^ k * ((1 + -w) ^ k)⁻¹ := by
  have e1 : 1 + w⁻¹ = (1 + w) * w⁻¹ := by field_simp; ring
  have e2 : 1 + -w⁻¹ = -1 * (1 + -w) * w⁻¹ := by field_simp; ring
  have hi := zpow_ne_zero k hw
  have h4 : ((-1 : F) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  rw [e1, e2, mul_zpow, mul_zpow, mul_zpow, inv_zpow]
  field_simp

end OSR.Toolkit
