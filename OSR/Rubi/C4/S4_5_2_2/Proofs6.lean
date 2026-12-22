module

public import OSR.Rubi.C4.S4_5_2_2.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S4_5_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.5.2.2 #19 for `a² < b²` and `b c d > 0`, over ℝ. -/
theorem rule19_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule19_nondegenerate.heads rule19_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule19_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, -, hcd, f0, a0, b0, c0, d0, hab, hbc⟩ := hcs
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ d = σ * c := by
    have : (c - d) * (c + d) = 0 := by linear_combination hcd
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hs2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hb : 0 < b * σ := by
    rw [show b * c * (σ * c) = c ^ 2 * (b * σ) by ring] at hbc
    exact pos_of_mul_pos_right hbc (sq_nonneg c)
  have hab' : |a| < b * σ := by
    refine abs_lt_of_sq_lt_sq ?_ hb.le
    rw [mul_pow, hs2, mul_one]; exact hab
  obtain ⟨hab1, hab2⟩ := abs_lt.1 hab'
  have hba : 0 < b * σ + a := by linarith
  have ecsc : ∀ u, Real.sin u ≠ 0 → Fn.csc u = σ / (σ * Real.sin u) := fun u hu => by
    simp only [Fn.csc]; field_simp
  have hs1 : ∀ u, -1 ≤ σ * Real.sin u ∧ σ * Real.sin u ≤ 1 := fun u => by
    have := Real.neg_one_le_sin u; have := Real.sin_le_one u
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hA : ∀ u, 0 < b * σ + a * (σ * Real.sin u) := fun u => by
    have h1 := hs1 u
    rcases le_total 0 a with h | h <;> nlinarith
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have e1 : ∀ u, Real.sin u ≠ 0 → a + b * Fn.csc u =
      (b * σ + a * (σ * Real.sin u)) / (σ * Real.sin u) := fun u hu => by
    rw [ecsc u hu]; field_simp; ring
  have h : ∀ᶠ v in 𝓝 t, 0 < σ * Real.sin (e + f * v) ∧ Real.sin (e + f * v) ≠ 0 := by
    filter_upwards [h1, h2] with v p1 p2
    refine ⟨?_, p1⟩
    rw [e1 _ p1] at p2
    by_contra hn
    have h5 : σ * Real.sin (e + f * v) < 0 := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero hs0 p1)
    exact absurd p2 (not_le.2 (div_neg_of_pos_of_neg (hA _) h5))
  have hl1 := h.mono fun v hv => (arcsinCos_bound hσ hv.1).1
  have hl2 := h.mono fun v hv => (arcsinCos_bound hσ hv.1).2
  have hdE := h.mono fun v hv =>
    (Or.inr (arcsinCos_dom hσ hv.1 hba (hA _)) : Heads.RealEllipticEDomain _ _)
  obtain ⟨pS, ps⟩ := h.self_of_nhds
  have dg := hasDerivAt_arcsinCos hσ pS
  have hS' := arcsinCos_param hσ pS hba
  have p1 : 0 < 1 + σ * Real.sin (e + f * t) := by linarith
  have e2 : ∀ v, 0 < σ * Real.sin (e + f * v) ∧ Real.sin (e + f * v) ≠ 0 →
      c + σ * c * Fn.csc (e + f * v) =
      c * (1 + σ * Real.sin (e + f * v)) / (σ * Real.sin (e + f * v)) := fun v hv => by
    have := hv.1.ne'
    rw [ecsc _ hv.2, eq_div_iff this, add_mul, mul_assoc (σ * c), div_mul_cancel₀ _ this]
    linear_combination c * hs2
  have e3 : b * c + a * (σ * c) = σ * c * (b * σ + a) := by linear_combination (-(b * c)) * hs2
  have hm : (a * (σ * c) + -(b * c)) * (σ * c * (b * σ + a))⁻¹ = (a + -(b * σ)) * (b * σ + a)⁻¹ := by
    have h0 := hba.ne'
    rw [mul_inv, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
    congr 1
    field_simp
    linear_combination b * hs2
  have har : ∀ v, 0 < σ * Real.sin (e + f * v) ∧ Real.sin (e + f * v) ≠ 0 →
      Real.arcsin (c * Real.cot (e + f * v) * (c + σ * c * Fn.csc (e + f * v))⁻¹) =
      σ * Real.arcsin (Real.cos (e + f * v) * (1 + σ * Real.sin (e + f * v))⁻¹) := fun v hv => by
    have k1 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    have k2 := hv.2
    have : c * Real.cot (e + f * v) * (c + σ * c * Fn.csc (e + f * v))⁻¹ =
        σ * (Real.cos (e + f * v) * (1 + σ * Real.sin (e + f * v))⁻¹) := by
      rw [e2 v hv, Real.cot_eq_cos_div_sin]; field_simp
    rw [this]
    rcases hσ with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_one_mul, Real.arcsin_neg]
  have hbd : ∀ᶠ v in 𝓝 t, -1 ≤ c * Real.cot (e + f * v) * (c + σ * c * Fn.csc (e + f * v))⁻¹ ∧
      c * Real.cot (e + f * v) * (c + σ * c * Fn.csc (e + f * v))⁻¹ ≤ 1 := h.mono fun v hv => by
    have k1 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    have k2 := hv.2
    have : c * Real.cot (e + f * v) * (c + σ * c * Fn.csc (e + f * v))⁻¹ =
        σ * (Real.cos (e + f * v) * (1 + σ * Real.sin (e + f * v))⁻¹) := by
      rw [e2 v hv, Real.cot_eq_cos_div_sin]; field_simp
    rw [this]
    have := arcsinCos_bound hσ hv.1
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  have hr1 : ∀ v, 0 < σ * Real.sin (e + f * v) ∧ Real.sin (e + f * v) ≠ 0 →
      c * (c + σ * c * Fn.csc (e + f * v))⁻¹ =
      σ * Real.sin (e + f * v) / (1 + σ * Real.sin (e + f * v)) := fun v hv => by
    have k1 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    rw [e2 v hv]; field_simp
  have hr2 : ∀ v, 0 < σ * Real.sin (e + f * v) ∧ Real.sin (e + f * v) ≠ 0 →
      c * (σ * c) * (a + b * Fn.csc (e + f * v)) * ((c + σ * c * Fn.csc (e + f * v))⁻¹ *
        (σ * c * (b * σ + a))⁻¹) = (b * σ + a * (σ * Real.sin (e + f * v))) /
        ((b * σ + a) * (1 + σ * Real.sin (e + f * v))) := fun v hv => by
    have k1 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    have k2 := hv.1
    have k3 := hv.2
    rw [e2 v hv, e1 _ hv.2]
    generalize b * σ + a = D at *
    field_simp
  simp only [e3, hm] at *
  have hb1 := hbd.mono fun v hv => hv.1
  have hb2 := hbd.mono fun v hv => hv.2
  have hdE' : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain
      (Real.arcsin (c * Real.cot (e + f * v) * (c + σ * c * Fn.csc (e + f * v))⁻¹))
      ((a + -(b * σ)) * (b * σ + a)⁻¹) := by
    filter_upwards [h, hdE] with v hv hd
    rw [har v hv]
    rcases hσ with rfl | rfl
    · rwa [one_mul]
    · rcases hd with hd | hd
      · exact .inl hd
      · exact .inr fun s hs => by have := hd s hs; rwa [neg_one_mul (Real.arcsin _), mul_neg s,
          Real.sin_neg, neg_sq]
  have h' := h.mono fun v hv => by
    have k1 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    have g1 := hr1 v hv
    have g2 := hr2 v hv
    exact (⟨hv.2, by rw [e1 _ hv.2]; exact div_pos (hA _) hv.1, by
      rw [e2 v hv]; exact div_ne_zero (mul_ne_zero c0 k1.ne') hv.1.ne',
      by rw [g1]; exact (div_pos hv.1 k1).le, by
      rw [g2]; exact div_pos (hA _) (mul_pos hba k1)⟩ : _ ∧ 0 < a + b * Fn.csc (e + f * v) ∧
        c + σ * c * Fn.csc (e + f * v) ≠ 0 ∧ 0 ≤ c * (c + σ * c * Fn.csc (e + f * v))⁻¹ ∧
        0 < c * (σ * c) * (a + b * Fn.csc (e + f * v)) * ((c + σ * c * Fn.csc (e + f * v))⁻¹ *
        (σ * c * (b * σ + a))⁻¹))
  have hn0 : σ * c * (b * σ + a) ≠ 0 := mul_ne_zero (mul_ne_zero hs0 c0) hba.ne'
  refine ⟨by ell_dom h', ?_⟩
  have hS2 : 1 - (a + -(b * σ)) * (b * σ + a)⁻¹ * Real.sin (σ * Real.arcsin (Real.cos (e + f * t) *
      (1 + σ * Real.sin (e + f * t))⁻¹)) ^ 2 =
      2 * (b * σ + a * (σ * Real.sin (e + f * t))) /
        ((b * σ + a) * (1 + σ * Real.sin (e + f * t))) := by
    refine Eq.trans ?_ hS'
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul (Real.arcsin _), Real.sin_neg, neg_sq]
  refine (((ampE (g := fun v => σ * Real.arcsin (Real.cos (e + f * v) *
    (1 + σ * Real.sin (e + f * v))⁻¹)) (dg.const_mul σ) hS2).const_mul
      (-(√(b * σ + a) * (f⁻¹ * (σ * c)⁻¹)))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have p2 : 0 < 1 + σ * Real.sin (e + f * v) := by linarith [hv.1]
    rw [hr1 v hv, hr2 v hv, har v hv, e1 _ hv.2, Real.sqrt_div hv.1.le, Real.sqrt_div (hA _).le,
      Real.sqrt_div (hA _).le, Real.sqrt_mul hba.le]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 (hA (e + f * v))
    have r3 := Real.sqrt_pos.2 p2
    have r4 := Real.sqrt_pos.2 hba
    generalize √(b * σ + a * (σ * Real.sin (e + f * v))) = Y at *
    generalize Heads.realEllipticE _ _ = Z
    field_simp
  · rw [e2 t ⟨pS, ps⟩, e1 _ ps, ecsc _ ps, Real.sqrt_div (by have := hA (e + f * t); positivity),
      Real.sqrt_mul zero_le_two, Real.sqrt_mul hba.le, Real.sqrt_div (hA _).le]
    have q1 := Real.sq_sqrt p1.le
    have q2 := Real.sq_sqrt pS.le
    have r1 := Real.sqrt_pos.2 pS
    have r2 := Real.sqrt_pos.2 (hA (e + f * t))
    have r3 := Real.sqrt_pos.2 p1
    have r4 := Real.sqrt_pos.2 hba
    generalize √(b * σ + a * (σ * Real.sin (e + f * t))) = Y at *
    generalize √(1 + σ * Real.sin (e + f * t)) = X at *
    rw [← q1]
    generalize √(σ * Real.sin (e + f * t)) = W at *
    rw [← q2]
    field_simp

end

end OSR.Rubi.S4_5_2_2
