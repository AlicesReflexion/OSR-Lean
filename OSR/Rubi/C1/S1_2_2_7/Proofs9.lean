module

public import OSR.Rubi.C1.S1_2_2_7.Stated4
public import OSR.Toolkit.EllipticPiReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.EllipticPi

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.7: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_2_2_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 1.2.2.7 #14, over ℝ. -/
theorem rule14_v2fractional_real :
    CRule.HoldsFX rule14.heads rule14 .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule14, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dG : HasDerivAt G (4 * c * t ^ 3) t := by
    rw [show G = fun v => a + c * v ^ 4 from funext fun v => (hG v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hG] at hF ⊢
  obtain ⟨hcd, hAB, ⟨-, hBA⟩, ⟨-, hKp⟩, A0, B0, d0, e0, a0, c0⟩ := hcs
  have hBA := Real.sqrt_ne_zero'.1 hBA
  have hKp := Real.sqrt_ne_zero'.1 hKp
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have hq4 : q ^ 4 = c * a⁻¹ := by rw [hcq]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < G v ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have pA := h.self_of_nhds.1.le
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have h1 : a * (1 + q ^ 4 * t ^ 4) < 0 := mul_neg_of_neg_of_pos ha (by positivity)
    have := hG t
    rw [hcq] at this; linarith
  have hm : (2⁻¹ : ℝ) < 1 := by norm_num
  have ee : ∀ v, G v = a * ((1 + (q * v) ^ 2) ^ 2 - 4 * 2⁻¹ * (q * v) ^ 2) := fun v => by
    rw [← hG, hcq]; ring
  have hG' : ∀ v, a + 0 * v ^ 2 + c * v ^ 4 = G v := fun v => by rw [← hG]; ring
  have hne : e + d * q ^ 2 ≠ 0 := fun h => hcd (by
    rw [hcq, show e = -(d * q ^ 2) by linear_combination h]; ring)
  have hK1 : 0 < c * d * e⁻¹ + a * e * d⁻¹ := by linarith
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(c * d * e⁻¹ + a * e * d⁻¹) = K := ⟨_, Real.sqrt_pos.2 hK1, rfl⟩
  have hK : K ^ 2 = -0 + c * d * e⁻¹ + a * e * d⁻¹ := by rw [← hKK, Real.sq_sqrt hK1.le]; ring
  have hde : 0 < d * e := by
    refine piSum_mul_pos (b := 0) ha hq hcq d0 e0 ?_ (by linarith)
    rw [hG', ee, mul_inv_cancel₀ hq.ne']
    refine mul_pos ha ?_
    linarith
  have hn := piSum_param hq d0 e0 hne hde
  have hf : ∀ v, 0 < G v → 0 ≤ G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √(G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(G v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => two_arctan_factor (q := q) (t := v) ha hv
  simp only [hqq, hKK] at *
  have hs := h.mono fun v hv => (⟨hv.1, hv.2, hf v hv.1⟩ : _ ∧ _ ∧ _)
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 *
      ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) 2⁻¹ :=
    h.mono fun v hv => (two_arctan_Pi ha hv.1 hm hn (ee v)).1
  refine ⟨by ell_dom hs, ?_⟩
  refine ((piSum_arctan (b := 0) ha hq hm hcq d0 e0 hn hG' h.self_of_nhds.1 hK0 hK (ee t) A).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 ha
    generalize √(G v) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z
    generalize Real.arctan (K * v * X⁻¹) = W
    have r3 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
    rw [hB]
    field_simp
    try ring
  · rw [hB]; ring

/-- RUBI 1.2.2.7 #13 for `b² < 4 a c` or `b/a > 0`, over ℝ. -/
theorem rule13_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule13_nondegenerate.heads rule13_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule13_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dG : HasDerivAt G (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show G = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hG v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hG] at hF ⊢
  obtain ⟨hcd, ⟨-, hba⟩, hAB, ⟨-, hBA⟩, ⟨-, hKp⟩, A0, B0, d0, e0, a0, b0, c0, hdb⟩ := hcs
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have hq4 : q ^ 4 = c * a⁻¹ := by rw [hcq]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < G v ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have pA := h.self_of_nhds.1.le
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hc : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have hGt := hG t
    rcases hdb with h | ⟨-, h⟩
    · have h4 : 4 * a * G t = (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rw [← hG]; ring
      have h5 : 0 < 4 * a * c - b ^ 2 := by linarith
      have h6 : 0 < (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rcases eq_or_ne t 0 with rfl | h0
        · simp; positivity
        · positivity
      have := mul_nonneg_of_nonpos_of_nonpos ha.le (neg_nonpos.2 pA)
      linarith
    · have hb : b < 0 := by
        have := mul_neg_of_pos_of_neg h ha
        rwa [inv_mul_cancel_right₀ a0] at this
      have := mul_nonneg_of_nonpos_of_nonpos hb.le (neg_nonpos.2 (sq_nonneg t))
      have := mul_nonneg_of_nonpos_of_nonpos hc.le (neg_nonpos.2 (sq_nonneg (t ^ 2)))
      nlinarith
  obtain ⟨hm, ee⟩ := quartic_param (b := b) hq4 hq ha (by
    rcases hdb with h | ⟨-, h⟩
    · left; linarith
    · right
      have := mul_pos h ha
      rwa [inv_mul_cancel_right₀ a0] at this)
  replace ee : ∀ v, G v = _ := fun v => (hG v).symm.trans (ee v)
  have hem : ∀ x : ℝ, x = 2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹))) →
      x = 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) := fun x h => by rw [h, hcq]; field_simp
  have hG' := hG
  rw [← hem _ rfl] at hm
  simp only [← hem _ rfl] at ee
  have hne : e + d * q ^ 2 ≠ 0 := fun h => hcd (by
    rw [hcq, show e = -(d * q ^ 2) by linear_combination h]; ring)
  have hK1 : 0 < -b + c * d * e⁻¹ + a * e * d⁻¹ := by linarith
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(-b + c * d * e⁻¹ + a * e * d⁻¹) = K := ⟨_, Real.sqrt_pos.2 hK1, rfl⟩
  have hK : K ^ 2 = -b + c * d * e⁻¹ + a * e * d⁻¹ := by rw [← hKK, Real.sq_sqrt hK1.le]
  have hde : 0 < d * e := by
    refine piSum_mul_pos (b := b) ha hq hcq d0 e0 ?_ (by linarith)
    rw [hG', ee, mul_inv_cancel₀ hq.ne']
    refine mul_pos ha ?_
    linarith
  have hn := piSum_param hq d0 e0 hne hde
  have hf : ∀ v, 0 < G v → 0 ≤ G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √(G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(G v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => two_arctan_factor (q := q) (t := v) ha hv
  simp only [hqq, hKK] at *
  have hs := h.mono fun v hv => (⟨hv.1, hv.2, hf v hv.1⟩ : _ ∧ _ ∧ _)
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 *
      ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) (2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹)))) :=
    h.mono fun v hv => (two_arctan_Pi ha hv.1 hm hn (ee v)).1
  refine ⟨by ell_dom hs, ?_⟩
  refine ((piSum_arctan (b := b) ha hq hm hcq d0 e0 hn hG' h.self_of_nhds.1 hK0 hK (ee t) A).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 ha
    generalize √(G v) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z
    generalize Real.arctan (K * v * X⁻¹) = W
    have r3 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
    rw [hB]
    field_simp
    try ring
  · rw [hB]; ring

/-- RUBI 1.2.2.7 #15 for `d e > 0` and (`b² < 4 a c` or `b/a > 0`), over ℝ. -/
theorem rule15_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule15_nondegenerate.heads rule15_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [rule15_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dG : HasDerivAt G (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show G = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hG v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hG] at hF ⊢
  obtain ⟨hcd, ⟨-, hba⟩, hAB, ⟨-, hBA⟩, ⟨-, hKp⟩, A0, B0, d0, e0, a0, b0, c0, hde, hdb⟩ := hcs
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have hq4 : q ^ 4 = c * a⁻¹ := by rw [hcq]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < G v ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have pA := h.self_of_nhds.1.le
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hc : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have hGt := hG t
    rcases hdb with h | ⟨-, h⟩
    · have h4 : 4 * a * G t = (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rw [← hG]; ring
      have h5 : 0 < 4 * a * c - b ^ 2 := by linarith
      have h6 : 0 < (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rcases eq_or_ne t 0 with rfl | h0
        · simp; positivity
        · positivity
      have := mul_nonneg_of_nonpos_of_nonpos ha.le (neg_nonpos.2 pA)
      linarith
    · have hb : b < 0 := by
        have := mul_neg_of_pos_of_neg h ha
        rwa [inv_mul_cancel_right₀ a0] at this
      have := mul_nonneg_of_nonpos_of_nonpos hb.le (neg_nonpos.2 (sq_nonneg t))
      have := mul_nonneg_of_nonpos_of_nonpos hc.le (neg_nonpos.2 (sq_nonneg (t ^ 2)))
      nlinarith
  obtain ⟨hm, ee⟩ := quartic_param (b := b) hq4 hq ha (by
    rcases hdb with h | ⟨-, h⟩
    · left; linarith
    · right
      have := mul_pos h ha
      rwa [inv_mul_cancel_right₀ a0] at this)
  replace ee : ∀ v, G v = _ := fun v => (hG v).symm.trans (ee v)
  have hem : ∀ x : ℝ, x = 2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹))) →
      x = 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) := fun x h => by rw [h, hcq]; field_simp
  have hG' := hG
  rw [← hem _ rfl] at hm
  simp only [← hem _ rfl] at ee
  have hne : e + d * q ^ 2 ≠ 0 := fun h => hcd (by
    rw [hcq, show e = -(d * q ^ 2) by linear_combination h]; ring)
  have hK1 : 0 < b + -(c * d * e⁻¹) + -(a * e * d⁻¹) := by linarith
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(b + -(c * d * e⁻¹) + -(a * e * d⁻¹)) = K := ⟨_, Real.sqrt_pos.2 hK1, rfl⟩
  have hK : K ^ 2 = b + -(c * d * e⁻¹) + -(a * e * d⁻¹) := by rw [← hKK, Real.sq_sqrt hK1.le]
  have hn := piSum_param hq d0 e0 hne hde
  have hf : ∀ v, 0 < G v → 0 ≤ G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √(G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(G v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => two_arctan_factor (q := q) (t := v) ha hv
  simp only [hqq, hKK] at *
  have hs := h.mono fun v hv => (⟨hv.1, hv.2, hf v hv.1⟩ : _ ∧ _ ∧ _)
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 *
      ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) (2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹)))) :=
    h.mono fun v hv => (two_arctan_Pi ha hv.1 hm hn (ee v)).1
  have key := fun v (hv : 0 < G v) =>
    piSum_arctanh (b := b) ha hq hm hcq hde hn hG' hv hK0 hK (ee v) A
  have hl1 := h.mono fun v hv => (key v hv.1).1.1
  have hl2 := h.mono fun v hv => (key v hv.1).1.2
  refine ⟨by ell_dom hs, ?_⟩
  refine ((key t h.self_of_nhds.1).2.congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 ha
    generalize √(G v) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z
    generalize Real.artanh (K * v * X⁻¹) = W
    have r3 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
    rw [hB]
    field_simp
    try ring
  · rw [hB]; ring

/-- RUBI 1.2.2.7 #31 for `B/A > 0`, `c d/e + a e/d > b`, and (`b² < 4 a c` or `b/a > 0`), over ℝ. -/
theorem listRule31_nondegenerate_v2fractional_real :
    CRule.HoldsFX listRule31_nondegenerate.heads listRule31_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [listRule31_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dG : HasDerivAt G (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show G = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hG v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hG] at hF ⊢
  obtain ⟨-, -, hcd, ⟨-, hba⟩, hAB, A0, B0, d0, e0, a0, b0, c0, ⟨-, hBA⟩, ⟨-, hKp⟩, hdb⟩ := hcs
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have hq4 : q ^ 4 = c * a⁻¹ := by rw [hcq]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < G v ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have pA := h.self_of_nhds.1.le
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hc : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have hGt := hG t
    rcases hdb with h | ⟨-, h⟩
    · have h4 : 4 * a * G t = (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rw [← hG]; ring
      have h5 : 0 < 4 * a * c - b ^ 2 := by linarith
      have h6 : 0 < (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rcases eq_or_ne t 0 with rfl | h0
        · simp; positivity
        · positivity
      have := mul_nonneg_of_nonpos_of_nonpos ha.le (neg_nonpos.2 pA)
      linarith
    · have hb : b < 0 := by
        have := mul_neg_of_pos_of_neg h ha
        rwa [inv_mul_cancel_right₀ a0] at this
      have := mul_nonneg_of_nonpos_of_nonpos hb.le (neg_nonpos.2 (sq_nonneg t))
      have := mul_nonneg_of_nonpos_of_nonpos hc.le (neg_nonpos.2 (sq_nonneg (t ^ 2)))
      nlinarith
  obtain ⟨hm, ee⟩ := quartic_param (b := b) hq4 hq ha (by
    rcases hdb with h | ⟨-, h⟩
    · left; linarith
    · right
      have := mul_pos h ha
      rwa [inv_mul_cancel_right₀ a0] at this)
  replace ee : ∀ v, G v = _ := fun v => (hG v).symm.trans (ee v)
  have hem : ∀ x : ℝ, x = 2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹))) →
      x = 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) := fun x h => by rw [h, hcq]; field_simp
  have hG' := hG
  rw [← hem _ rfl] at hm
  simp only [← hem _ rfl] at ee
  have hne : e + d * q ^ 2 ≠ 0 := fun h => hcd (by
    rw [hcq, show e = -(d * q ^ 2) by linear_combination h]; ring)
  have hK1 : 0 < -b + c * d * e⁻¹ + a * e * d⁻¹ := by linarith
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(-b + c * d * e⁻¹ + a * e * d⁻¹) = K := ⟨_, Real.sqrt_pos.2 hK1, rfl⟩
  have hK : K ^ 2 = -b + c * d * e⁻¹ + a * e * d⁻¹ := by rw [← hKK, Real.sq_sqrt hK1.le]
  have hde : 0 < d * e := by
    refine piSum_mul_pos (b := b) ha hq hcq d0 e0 ?_ (by linarith)
    rw [hG', ee, mul_inv_cancel₀ hq.ne']
    refine mul_pos ha ?_
    linarith
  have hn := piSum_param hq d0 e0 hne hde
  have en : -((B * d + -(A * e)) ^ 2 * (B⁻¹ * (A⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) =
      -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) := by
    rw [hB]; field_simp; ring
  have em : 2⁻¹ + -(b * A * (B⁻¹ * (a⁻¹ * 4⁻¹))) = (2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹)))) := by rw [hB]; field_simp
  have hf : ∀ v, 0 < G v → A + B * v ^ 2 ≠ 0 ∧ 0 ≤ A ^ 2 * G v * (((A + B * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √(A ^ 2 * G v * (((A + B * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(G v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => by
      have h5 := two_arctan_factor (q := q) (t := v) ha hv
      have h6 : A + B * v ^ 2 = A * (1 + q ^ 2 * v ^ 2) := by rw [hB]; ring
      have h7 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
      have : A ^ 2 * G v * (((A + B * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
          G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) := by
        rw [h6]; field_simp
      rw [this]
      exact ⟨by rw [h6]; exact mul_ne_zero A0 h7.ne', h5⟩
  simp only [hqq, hKK, en, em] at *
  have hs := h.mono fun v hv => (⟨hv.1, hv.2, hf v hv.1⟩ : _ ∧ _ ∧ _)
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 *
      ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) (2⁻¹ + -(b * ((q ^ 2)⁻¹ * (a⁻¹ * 4⁻¹)))) :=
    h.mono fun v hv => (two_arctan_Pi ha hv.1 hm hn (ee v)).1
  refine ⟨by ell_dom hs, ?_⟩
  refine ((piSum_arctan (b := b) ha hq hm hcq d0 e0 hn hG' h.self_of_nhds.1 hK0 hK (ee t) A).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2.2, show A + B * v ^ 2 = A * (1 + q ^ 2 * v ^ 2) by rw [hB]; ring]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 ha
    generalize √(G v) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z
    generalize Real.arctan (K * v * X⁻¹) = W
    have r3 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
    rw [hB]
    field_simp
    try ring
  · rw [hB]; ring

/-- RUBI 1.2.2.7 #32 for `B/A > 0` and `c d/e + a e/d > 0`, over ℝ. -/
theorem listRule32_nondegenerate_v2fractional_real :
    CRule.HoldsFX listRule32_nondegenerate.heads listRule32_nondegenerate .real := by
  refine ⟨ellipticPi_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvPi : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = Heads.realEllipticPi n φ m :=
    fun n φ m => (ReadsPi.real hE n φ m).1
  have hdPi : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔
    Heads.RealEllipticPiDomain n φ m := fun n φ m => (ReadsPi.real hE n φ m).2
  simp [listRule32_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvPi, hdPi, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨G, hG⟩ : ∃ f : ℝ → ℝ, ∀ v, a + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dG : HasDerivAt G (4 * c * t ^ 3) t := by
    rw [show G = fun v => a + c * v ^ 4 from funext fun v => (hG v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hG] at hF ⊢
  obtain ⟨-, hcd, -, hAB, A0, B0, d0, e0, a0, c0, ⟨-, hBA⟩, -, hKp⟩ := hcs
  obtain ⟨q, hq, hqq⟩ : ∃ q, 0 < q ∧ √(B * A⁻¹) = q := ⟨_, Real.sqrt_pos.2 hBA, rfl⟩
  have hq2 : B * A⁻¹ = q ^ 2 := by rw [← hqq, Real.sq_sqrt hBA.le]
  have hB : B = q ^ 2 * A := by rw [← hq2]; field_simp
  have hcq : c = a * q ^ 4 := by
    have : A ^ 2 * (c - a * q ^ 4) = 0 := by rw [hB] at hAB; linear_combination hAB
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have hq4 : q ^ 4 = c * a⁻¹ := by rw [hcq]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < G v ∧ d + e * v ^ 2 ≠ 0 := hF.2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  have pA := h.self_of_nhds.1.le
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have h1 : a * (1 + q ^ 4 * t ^ 4) < 0 := mul_neg_of_neg_of_pos ha (by positivity)
    have := hG t
    rw [hcq] at this; linarith
  have hm : (2⁻¹ : ℝ) < 1 := by norm_num
  have ee : ∀ v, G v = a * ((1 + (q * v) ^ 2) ^ 2 - 4 * 2⁻¹ * (q * v) ^ 2) := fun v => by
    rw [← hG, hcq]; ring
  have hG' : ∀ v, a + 0 * v ^ 2 + c * v ^ 4 = G v := fun v => by rw [← hG]; ring
  have hne : e + d * q ^ 2 ≠ 0 := fun h => hcd (by
    rw [hcq, show e = -(d * q ^ 2) by linear_combination h]; ring)
  have hK1 : 0 < c * d * e⁻¹ + a * e * d⁻¹ := by linarith
  obtain ⟨K, hK0, hKK⟩ : ∃ K, 0 < K ∧ √(c * d * e⁻¹ + a * e * d⁻¹) = K := ⟨_, Real.sqrt_pos.2 hK1, rfl⟩
  have hK : K ^ 2 = -0 + c * d * e⁻¹ + a * e * d⁻¹ := by rw [← hKK, Real.sq_sqrt hK1.le]; ring
  have hde : 0 < d * e := by
    refine piSum_mul_pos (b := 0) ha hq hcq d0 e0 ?_ (by linarith)
    rw [hG', ee, mul_inv_cancel₀ hq.ne']
    refine mul_pos ha ?_
    linarith
  have hn := piSum_param hq d0 e0 hne hde
  have en : -((B * d + -(A * e)) ^ 2 * (B⁻¹ * (A⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) =
      -((e + -(d * q ^ 2)) ^ 2 * ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹)))) := by
    rw [hB]; field_simp; ring
  have hf : ∀ v, 0 < G v → A + B * v ^ 2 ≠ 0 ∧ 0 ≤ A ^ 2 * G v * (((A + B * v ^ 2) ^ 2)⁻¹ * a⁻¹) ∧
      √(A ^ 2 * G v * (((A + B * v ^ 2) ^ 2)⁻¹ * a⁻¹)) = √(G v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => by
      have h5 := two_arctan_factor (q := q) (t := v) ha hv
      have h6 : A + B * v ^ 2 = A * (1 + q ^ 2 * v ^ 2) := by rw [hB]; ring
      have h7 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
      have : A ^ 2 * G v * (((A + B * v ^ 2) ^ 2)⁻¹ * a⁻¹) =
          G v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) := by
        rw [h6]; field_simp
      rw [this]
      exact ⟨by rw [h6]; exact mul_ne_zero A0 h7.ne', h5⟩
  simp only [hqq, hKK, en] at *
  have hs := h.mono fun v hv => (⟨hv.1, hv.2, hf v hv.1⟩ : _ ∧ _ ∧ _)
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticPiDomain (-((e + -(d * q ^ 2)) ^ 2 *
      ((q ^ 2)⁻¹ * (e⁻¹ * (d⁻¹ * 4⁻¹))))) (2 * Real.arctan (q * v)) 2⁻¹ :=
    h.mono fun v hv => (two_arctan_Pi ha hv.1 hm hn (ee v)).1
  refine ⟨by ell_dom hs, ?_⟩
  refine ((piSum_arctan (b := 0) ha hq hm hcq d0 e0 hn hG' h.self_of_nhds.1 hK0 hK (ee t) A).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2.2, show A + B * v ^ 2 = A * (1 + q ^ 2 * v ^ 2) by rw [hB]; ring]
    have r1 := Real.sqrt_pos.2 hv.1
    have r2 := Real.sqrt_pos.2 ha
    generalize √(G v) = X at *
    generalize √a = Y at *
    generalize Heads.realEllipticPi _ _ _ = Z
    generalize Real.arctan (K * v * X⁻¹) = W
    have r3 : 0 < 1 + q ^ 2 * v ^ 2 := by positivity
    rw [hB]
    field_simp
    try ring
  · rw [hB]; ring

end

end OSR.Rubi.S1_2_2_7
