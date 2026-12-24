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

end OSR.Toolkit
