module

public import OSR.Rubi.C1.S1_1_2_5.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticPi

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_1_2_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.3.5 #19 for `e > 0`, over ℝ. -/
theorem rule19_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule19_nondegenerate.heads rule19_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule19_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hdc⟩, c0, d0, a0, b0, e0, f0, he⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  obtain ⟨k, hk⟩ : ∃ k, d * c⁻¹ = k := ⟨_, rfl⟩
  have hd : d = k * c := by rw [← hk]; field_simp
  have eC : ∀ v, c + d * v ^ 2 = c * (1 + k * v ^ 2) := fun v => by rw [hd]; ring
  rw [hk] at hdc
  have pP : ∀ v, 0 < 1 + k * v ^ 2 := fun v => by positivity
  have hc : 0 < c := by
    have := h1.self_of_nhds
    rw [eC] at this
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left this (pP t)) (Ne.symm c0)
  have h : ∀ᶠ v in 𝓝 t, 0 < e + f * v ^ 2 ∧ a + b * v ^ 2 ≠ 0 := h3.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have hq2 := Real.sq_sqrt hdc.le
  have hq := Real.sqrt_pos.2 hdc
  have em : 1 + -(c * f * (e⁻¹ * d⁻¹)) = 1 - f / (e * k) := by rw [hd]; field_simp; ring
  have en : 1 + -(b * c * (d⁻¹ * a⁻¹)) = 1 - b / (a * k) := by rw [hd]; field_simp; ring
  simp only [hk, eC, em, en] at *
  have e1 : ∀ v, 1 + (1 - (1 - f / (e * k))) * (√k * v) ^ 2 = (e + f * v ^ 2) / e := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hN : ∀ v, 1 - (1 - b / (a * k)) * Real.sin (Real.arctan (√k * v)) ^ 2 =
      (a + b * v ^ 2) / (a * (1 + k * v ^ 2)) := fun v => by
    have := pP v
    rw [sin_arctan_sq, mul_pow, hq2]; field_simp; ring
  have hS : ∀ v, 1 - (1 - f / (e * k)) * Real.sin (Real.arctan (√k * v)) ^ 2 =
      (e + f * v ^ 2) / (e * (1 + k * v ^ 2)) := fun v => by
    have := pP v
    rw [sin_arctan_sq, mul_pow, hq2]; field_simp; ring
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (1 - b / (a * k)) (Real.arctan (√k * v))
      (1 - f / (e * k)) := h.mono fun v hv => by
    refine ⟨arctan_dom_real (by rw [e1]; exact div_pos hv.1 he), ?_, fun _ =>
      abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩⟩
    rw [hN]
    exact div_ne_zero hv.2 (mul_ne_zero a0 (pP v).ne')
  have e2 : ∀ v, c * (e + f * v ^ 2) * ((c * (1 + k * v ^ 2))⁻¹ * e⁻¹) =
      (e + f * v ^ 2) / (e * (1 + k * v ^ 2)) := fun v => by have := pP v; field_simp
  simp only [e2]
  have h' : ∀ᶠ v in 𝓝 t, 0 < e + f * v ^ 2 ∧ a + b * v ^ 2 ≠ 0 ∧ 0 < 1 + k * v ^ 2 ∧
      0 < (e + f * v ^ 2) / (e * (1 + k * v ^ 2)) := h.mono fun v hv =>
    ⟨hv.1, hv.2, pP v, div_pos hv.1 (mul_pos he (pP v))⟩
  refine ⟨by ell_dom h', ?_⟩
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  refine (((ampPi (g := fun v => Real.arctan (√k * v)) hdm.self_of_nhds dq.arctan (hS t)
    (hN t)).const_mul (√c * (√k)⁻¹ * (√e)⁻¹ * a⁻¹)).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have p2 := pP v
    rw [Real.sqrt_div hv.1.le, Real.sqrt_mul he.le, Real.sqrt_mul hc.le]
    have q1 := Real.sq_sqrt hc.le
    have q2 := Real.sq_sqrt he.le
    have := Real.sqrt_pos.2 p2
    have := Real.sqrt_pos.2 hv.1
    have := Real.sqrt_pos.2 hc
    have := Real.sqrt_pos.2 he
    generalize √(1 + k * v ^ 2) = X at *
    generalize √c = Z at *
    generalize √e = W at *
    generalize √(e + f * v ^ 2) = Y at *
    field_simp
    simp only [q1, q2]
    try ring
  · have p2 := pP t
    obtain ⟨p3, p4⟩ := h.self_of_nhds
    rw [Real.sqrt_div p3.le, Real.sqrt_mul he.le, Real.sqrt_mul hc.le, mul_pow, hq2]
    have q1 := Real.sq_sqrt p2.le
    have := Real.sqrt_pos.2 p2
    have := Real.sqrt_pos.2 p3
    have := Real.sqrt_pos.2 he
    generalize √(1 + k * t ^ 2) = X at *
    generalize √e = W at *
    generalize √(e + f * t ^ 2) = Y at *
    generalize a + b * t ^ 2 = D at *
    rw [← q1]
    field_simp

end

end OSR.Rubi.S1_1_2_5
