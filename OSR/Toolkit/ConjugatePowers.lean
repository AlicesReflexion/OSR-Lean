module

public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # Powers of two factors with a real sum

For a real `a ≠ 0` of either sign, a power of `(a + z) (a - z)` is the product of the powers: the imaginary parts of the
factors are opposite, so their angles have opposite signs, and the sum of the angles stays in `(-π, π)`. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

structure ConjugatePowers {𝕜 : Type} [RCLike 𝕜] (I : Interp 𝕜) (P : PowerExt I) : Prop where
  mul : ∀ a z p, I.lt 0 (a ^ 2) → P.powDefined (a + z) p → P.powDefined (a - z) p →
    P.powDefined ((a + z) * (a - z)) p ∧
      P.pow ((a + z) * (a - z)) p = P.pow (a + z) p * P.pow (a - z) p

theorem ConjugatePowers.realWith (E : Ext ℝ) :
    ConjugatePowers (Interp.real.withExt E) (PowerExt.realWith E) where
  mul a z p ha h1 h2 := by
    have ha : 0 < a ^ 2 := ha
    rcases lt_or_gt_of_ne (fun h => by simp [h] at ha : a ≠ 0) with h | h
    · have hz : ∀ k : ℤ, p = k → a + z ≠ 0 → a - z ≠ 0 →
          (0 < (a + z) * (a - z) ∨ ((a + z) * (a - z) ≠ 0 ∧ ∃ k : ℤ, p = k)) ∧
            ((a + z) * (a - z)) ^ p = (a + z) ^ p * (a - z) ^ p := by
        rintro k rfl h1 h2
        exact ⟨.inr ⟨mul_ne_zero h1 h2, k, rfl⟩, by
          rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]⟩
      rcases h1 with h1 | ⟨h1, k, hk⟩
      · rcases h2 with h2 | ⟨h2, k, hk⟩
        · linarith
        · exact hz k hk h1.ne' h2
      · exact hz k hk h1 (h2.elim (fun h => ne_of_gt h) fun h => h.1)
    · exact (PowerIdentities.realWith E).conj a z p h h1 h2

theorem ConjugatePowers.complexWith (E : Ext ℂ) :
    ConjugatePowers (Interp.complex.withExt E) (PowerExt.complexWith E) where
  mul a z p ha h1 h2 := by
    have hz : ∀ k : ℤ, p = k → a + z ≠ 0 → a - z ≠ 0 →
        (PowerExt.complexWith E).powDefined ((a + z) * (a - z)) p ∧
          ((a + z) * (a - z)) ^ p = (a + z) ^ p * (a - z) ^ p := by
      rintro k rfl h1 h2
      exact ⟨.inr ⟨mul_ne_zero h1 h2, k, rfl⟩, by
        rw [Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow]⟩
    have ha0 : a.im = 0 := by
      have h3 : (0 : ℝ) = (a ^ 2).im := by simpa using ha.1.symm.trans ha.2.1.symm
      have h4 : (0 : ℝ) < (a ^ 2).re := by simpa using ha.2.2
      simp only [pow_two, Complex.mul_im, Complex.mul_re] at h3 h4
      have h5 : a.re * a.im = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h | h
      · rw [h] at h4
        nlinarith [mul_self_nonneg a.im]
      · exact h
    rcases h1 with h1 | ⟨h1, k, hk⟩
    · rcases h2 with h2 | ⟨h2, k, hk⟩
      · have n1 := Complex.slitPlane_ne_zero h1
        have n2 := Complex.slitPlane_ne_zero h2
        have i1 : (a + z).im = z.im := by simp [ha0]
        have i2 : (a - z).im = -z.im := by simp [ha0]
        have l1 := Complex.neg_pi_lt_arg (a + z)
        have l2 := Complex.neg_pi_lt_arg (a - z)
        have u1 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 h1).1
        have u2 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 h2).1
        have h : -Real.pi < Complex.arg (a + z) + Complex.arg (a - z) ∧
            Complex.arg (a + z) + Complex.arg (a - z) < Real.pi := by
          rcases lt_trichotomy z.im 0 with h | h | h
          · have k1 := Complex.arg_neg_iff.2 (i1.trans_lt h)
            have k2 := Complex.arg_nonneg_iff.2 (by rw [i2]; linarith : 0 ≤ (a - z).im)
            constructor <;> linarith
          · have k1 : Complex.arg (a + z) = 0 := Complex.arg_eq_zero_iff.2
              ⟨(h1.resolve_right (by rw [i1]; exact not_not.2 h)).le, i1.trans h⟩
            have k2 : Complex.arg (a - z) = 0 := Complex.arg_eq_zero_iff.2
              ⟨(h2.resolve_right (by rw [i2, h, neg_zero]; exact not_not.2 rfl)).le, by rw [i2, h, neg_zero]⟩
            rw [k1, k2]
            constructor <;> linarith [Real.pi_pos]
          · have k1 := Complex.arg_nonneg_iff.2 (by rw [i1]; exact h.le : 0 ≤ (a + z).im)
            have k2 := Complex.arg_neg_iff.2 (by rw [i2]; linarith : (a - z).im < 0)
            constructor <;> linarith
        refine ⟨.inl ?_, Complex.mul_cpow (by rw [Set.mem_Ioc]; exact ⟨h.1, h.2.le⟩) p⟩
        rw [Complex.mem_slitPlane_iff_arg, Complex.arg_mul n1 n2 ⟨h.1, h.2.le⟩]
        exact ⟨h.2.ne, mul_ne_zero n1 n2⟩
      · exact hz k hk (Complex.slitPlane_ne_zero h1) h2
    · exact hz k hk h1 (h2.elim Complex.slitPlane_ne_zero fun h => h.1)

end OSR.Toolkit
