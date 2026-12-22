module

public import OSR.Rubi.C1.S1_1_2_3.Stated3
public import OSR.Rubi.C1.S1_1_2_3.Stated4
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_1_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.1.3.3 #40, over ℝ. -/
theorem rule43_v2fractional_real :
    CRule.HoldsFX rule43.heads rule43 .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule43, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t) t := by
    rw [show A = fun v => a + b * v ^ 2 from funext fun v => (hA v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  obtain ⟨C, hC⟩ : ∃ f : ℝ → ℝ, ∀ v, c + d * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dC : HasDerivAt C (2 * d * t) t := by
    rw [show C = fun v => c + d * v ^ 2 from funext fun v => (hC v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  simp only [hA, hC] at hF ⊢
  obtain ⟨⟨-, hdc⟩, ⟨-, hba⟩, a0, b0, c0, d0⟩ := hcs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < C v := h3.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (left_ne_zero_of_mul this), pos_of_sqrt_ne (right_ne_zero_of_mul this)⟩
  obtain ⟨pA, pC⟩ := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hb : b < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have := hA t; nlinarith [sq_nonneg t]
  have hc : 0 < c := by
    by_contra hn
    have hc : c < 0 := lt_of_le_of_ne (not_lt.1 hn) c0
    have hd : d < 0 := by
      have := mul_neg_of_pos_of_neg hdc hc
      rwa [inv_mul_cancel_right₀ c0] at this
    have := hC t; nlinarith [sq_nonneg t]
  have hq2 := Real.sq_sqrt hdc.le
  have hq := Real.sqrt_pos.2 hdc
  generalize √(d * c⁻¹) = q at *
  have e1 : ∀ v, 1 + (1 - (1 + -(b * c * (d⁻¹ * a⁻¹)))) * (q * v) ^ 2 = A v / a := fun v => by
    rw [← hA, mul_pow, hq2]; field_simp; ring
  have e2 : ∀ v, 1 + (q * v) ^ 2 = C v / c := fun v => by
    rw [← hC, mul_pow, hq2]; field_simp
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have hs : ∀ v, 0 < A v ∧ 0 < C v → √(c * A v * ((C v)⁻¹ * a⁻¹)) = √c * √(A v) / (√(C v) * √a) :=
    fun v hv => by
      rw [show c * A v * ((C v)⁻¹ * a⁻¹) = c * A v / (C v * a) by field_simp,
        Real.sqrt_div (by have := hv.1; positivity), Real.sqrt_mul hc.le, Real.sqrt_mul hv.2.le]
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (q * v))
      (1 + -(b * c * (d⁻¹ * a⁻¹))) := h.mono fun v hv =>
    arctan_dom_real (by rw [e1]; exact div_pos hv.1 ha)
  refine ⟨by ell_dom h, ?_⟩
  refine (((arctanF_real (w := fun v => q * v) (by rw [e1]; exact div_pos pA ha) dq).const_mul
    ((√a)⁻¹ * (√c)⁻¹ * q⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have := hv.1
    have := hv.2
    have ha2 := Real.sq_sqrt ha.le
    rw [hs v hv]
    field_simp
    rw [ha2]
  · rw [e1, e2, Real.sqrt_div pA.le, Real.sqrt_div pC.le]
    field_simp

/-- RUBI 1.1.3.3 #33, over ℝ. -/
theorem rule35_v2fractional_real :
    CRule.HoldsFX rule35.heads rule35 .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule35, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t) t := by
    rw [show A = fun v => a + b * v ^ 2 from funext fun v => (hA v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  obtain ⟨C, hC⟩ : ∃ f : ℝ → ℝ, ∀ v, c + d * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dC : HasDerivAt C (2 * d * t) t := by
    rw [show C = fun v => c + d * v ^ 2 from funext fun v => (hC v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  simp only [hA, hC] at hF ⊢
  obtain ⟨⟨-, hba⟩, ⟨-, hdc⟩, a0, b0, c0, d0⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [pow_three_halves_real] at h3 ⊢
  have h2 : ∀ᶠ v in 𝓝 t, 0 < C v := (h2.and h3).mono fun v hv =>
    lt_of_le_of_ne (pow_three_halves_defined hv.1) fun h =>
      ne_of_neg_one_real hv.2 id (by rw [← h]; simp)
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < C v := by
    have h4 : ∀ᶠ v in 𝓝 t, 0 < A v := by
      simp only [← hA] at h1 ⊢
      exact quadratic_pos a0 b0 h1
    exact h4.and h2
  obtain ⟨pA, pC⟩ := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hb : b < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have := hA t; nlinarith [sq_nonneg t]
  have hc : 0 < c := by
    by_contra hn
    have hc : c < 0 := lt_of_le_of_ne (not_lt.1 hn) c0
    have hd : d < 0 := by
      have := mul_neg_of_pos_of_neg hdc hc
      rwa [inv_mul_cancel_right₀ c0] at this
    have := hC t; nlinarith [sq_nonneg t]
  have hq2 := Real.sq_sqrt hdc.le
  have hq := Real.sqrt_pos.2 hdc
  generalize √(d * c⁻¹) = q at *
  have e1 : ∀ v, 1 + (1 - (1 + -(b * c * (d⁻¹ * a⁻¹)))) * (q * v) ^ 2 = A v / a := fun v => by
    rw [← hA, mul_pow, hq2]; field_simp; ring
  have e2 : ∀ v, 1 + (q * v) ^ 2 = C v / c := fun v => by
    rw [← hC, mul_pow, hq2]; field_simp
  have dq : HasDerivAt (fun v => q * v) q t := by simpa using (hasDerivAt_id t).const_mul q
  have hs : ∀ v, 0 < A v ∧ 0 < C v → √(c * A v * ((C v)⁻¹ * a⁻¹)) = √c * √(A v) / (√(C v) * √a) :=
    fun v hv => by
      rw [show c * A v * ((C v)⁻¹ * a⁻¹) = c * A v / (C v * a) by field_simp,
        Real.sqrt_div (by have := hv.1; positivity), Real.sqrt_mul hc.le, Real.sqrt_mul hv.2.le]
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (q * v))
      (1 + -(b * c * (d⁻¹ * a⁻¹))) := h.mono fun v hv =>
    arctan_dom_real (by rw [e1]; exact div_pos hv.1 ha)
  have hdm := hdm.mono fun v hv => Or.inr (a := 1 + -(b * c * (d⁻¹ * a⁻¹)) ≤ 1) hv
  refine ⟨by ell_dom h, ?_⟩
  refine (((arctanE_real (m := 1 + -(b * c * (d⁻¹ * a⁻¹))) (w := fun v => q * v)
    (by rw [e1]; exact div_pos pA ha) dq).const_mul (√a * (√c)⁻¹ * q⁻¹ * c⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have := hv.1
    have := hv.2
    rw [hs v hv]
    field_simp
  · rw [e1, e2, Real.sqrt_div pA.le, Real.sqrt_div pC.le]
    have := Real.sq_sqrt pC.le
    field_simp
    linear_combination this

/-- RUBI 1.1.2.3 #61, over ℝ. -/
theorem rule49_v2fractional_real :
    CRule.HoldsFX rule49.heads rule49 .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule49, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t) t := by
    rw [show A = fun v => a + b * v ^ 2 from funext fun v => (hA v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  obtain ⟨C, hC⟩ : ∃ f : ℝ → ℝ, ∀ v, c + d * v ^ 2 = f v := ⟨_, fun _ => rfl⟩
  have dC : HasDerivAt C (2 * d * t) t := by
    rw [show C = fun v => c + d * v ^ 2 from funext fun v => (hC v).symm]
    exact ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).congr_deriv (by simp; ring)
  simp only [hA, hC] at hF ⊢
  obtain ⟨⟨-, hdc⟩, hab, ha, hc, b0, d0⟩ := hcs
  have hd : 0 < d := by simpa [hc.ne'] using mul_pos hdc hc
  obtain ⟨h1, h2, h3⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < C v ∧ 0 < d * v ^ 2 := by
    have h4 : ∀ᶠ v in 𝓝 t, 0 < A v := by
      simp only [← hA] at h1 ⊢
      exact quadratic_pos ha.ne b0 h1
    filter_upwards [h4, h3] with v g1 g3
    refine ⟨g1, pos_of_sqrt_ne (ne_of_neg_one_real g3 id), ?_⟩
    have : v ≠ 0 := fun h => by rw [← hA, h] at g1; simp at g1; linarith
    positivity
  obtain ⟨pA, pC, pd⟩ := h.self_of_nhds
  have t0 : t ≠ 0 := fun h => by rw [h] at pd; simp at pd
  have hw : ∀ v, 0 < C v → (√2 * √c * (√(C v))⁻¹) ^ 2 = 2 * c / C v := fun v hv => by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hv.le, Real.sq_sqrt hc.le, Real.sq_sqrt two_pos.le]
    rfl
  have e1 : ∀ v, 0 < C v → 1 - 2 * c / C v = c * A v / (-a * C v) := fun v hv => by
    have : a ≠ 0 := ha.ne
    rw [eq_div_iff (by simp [this, hv.ne'])]
    field_simp
    rw [← hC, ← hA]; linear_combination -v ^ 2 * hab
  have e2 : ∀ v, 0 < C v → 1 - 2⁻¹ * (2 * c / C v) = d * v ^ 2 / C v := fun v hv => by
    field_simp; rw [← hC]; ring
  have e3 : ∀ v, 0 < A v ∧ 0 < C v ∧ 0 < d * v ^ 2 → 0 < 1 - 2 * c / C v := fun v hv => by
    rw [e1 v hv.2.1]
    exact div_pos (mul_pos hc hv.1) (mul_pos (neg_pos.2 ha) hv.2.1)
  have hle := h.mono fun v hv => abs_le_of_sq (hw v hv.2.1) (e3 v hv).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (Real.arcsin (√2 * √c * (√(C v))⁻¹)) 2⁻¹ :=
    .of_forall fun v => .inl (by norm_num)
  refine ⟨by ell_dom h, ?_⟩
  have dX := dA.sqrt pA.ne'
  have dY := dC.sqrt pC.ne'
  have pY := Real.sqrt_pos.2 pC
  have dw := (dY.fun_inv pY.ne').const_mul (√2 * √c)
  have das := hasDerivAt_arcsin_of_sq dw (hw t pC) (e3 t ⟨pA, pC, pd⟩)
  have dE := ampE (m := 2⁻¹) das (by
    rw [Real.sin_arcsin hle.self_of_nhds.1 hle.self_of_nhds.2, hw t pC, e2 t pC])
  refine ((((hasDerivAt_id' t).fun_mul dX).fun_mul (dY.fun_inv pY.ne')).fun_add
    (dE.const_mul (√(-(2 * a)) * (t * (√(d * t ^ 2))⁻¹)))).congr_of_eventuallyEq
      ((sign_eventually hd t0).mono fun v hv => ?_) |>.congr_deriv ?_
  · dsimp only
    rw [← hv]; ring
  · have na : 0 < -a := neg_pos.2 ha
    rw [e1 t pC, show -(2 * a) = 2 * -a by ring, Real.sqrt_mul two_pos.le, Real.sqrt_div pd.le,
      Real.sqrt_div (mul_pos hc pA).le, Real.sqrt_mul hc.le, Real.sqrt_mul na.le]
    have q1 := Real.sq_sqrt pC.le
    have q2 := Real.sq_sqrt pA.le
    have q3 := Real.sq_sqrt hc.le
    have q4 := Real.sq_sqrt na.le
    have q5 := Real.sq_sqrt (zero_le_two (α := ℝ))
    have q6 := hA t
    have q7 := hC t
    have pX := Real.sqrt_pos.2 pA
    have ps := Real.sqrt_pos.2 hc
    have pa := Real.sqrt_pos.2 na
    have pr := Real.sqrt_pos.2 pd
    generalize √(A t) = X at *
    generalize √(C t) = Y at *
    generalize √c = s at *
    generalize √(-a) = u at *
    generalize √(d * t ^ 2) = r at *
    generalize √2 = w at *
    field_simp
    linear_combination t ^ 2 * hab + t ^ 2 * b * (q1 - q7) - t ^ 2 * d * (q2 - q6) -
      t ^ 2 * d * u ^ 2 * q5 - 2 * t ^ 2 * d * q4

/-- RUBI 1.1.2.3 #25 for `c > 0`, over ℝ. -/
theorem rule8_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule8_nondegenerate.heads rule8_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule8_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbc, ha, hd, b0, -, hc⟩ := hcs
  obtain ⟨-, h2⟩ := hF
  have hb : b = -(a * d / c) := by field_simp; linear_combination hbc
  have eA : ∀ v, a + b * v ^ 2 = a / c * (c - d * v ^ 2) := fun v => by rw [hb]; field_simp; ring
  simp only [eA] at *
  have p1 : ∀ v, 0 < c + d * v ^ 2 := fun v => by positivity
  have h : ∀ᶠ v in 𝓝 t, 0 < c - d * v ^ 2 := h2.mono fun v hv => by
    have := pos_of_sqrt_ne (left_ne_zero_of_mul (ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2))
    exact pos_of_mul_pos_right this (by positivity)
  have hw : ∀ v, (√2 * √d * v * (√(c + d * v ^ 2))⁻¹) ^ 2 = 2 * d * v ^ 2 / (c + d * v ^ 2) :=
    fun v => by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (p1 v).le, Real.sq_sqrt hd.le,
        Real.sq_sqrt zero_le_two]; rfl
  have e1 : ∀ v, 1 - 2 * d * v ^ 2 / (c + d * v ^ 2) = (c - d * v ^ 2) / (c + d * v ^ 2) :=
    fun v => by have := p1 v; field_simp; ring
  have hl := h.mono fun v hv => abs_le_of_sq (hw v) (by rw [e1]; have := p1 v; positivity)
  have hl1 := hl.mono fun v hv => hv.1
  have hl2 := hl.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain
      (Real.arcsin (√2 * √d * v * (√(c + d * v ^ 2))⁻¹)) 2⁻¹ :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one (by norm_num) _
  have pA := h.self_of_nhds
  have pC := p1 t
  have dC : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c).congr_deriv (by simp; ring)
  have dw : HasDerivAt (fun v => √2 * √d * v * (√(c + d * v ^ 2))⁻¹)
      (√2 * √d * c / (√(c + d * t ^ 2) * (c + d * t ^ 2))) t := by
    refine (((hasDerivAt_id' t).const_mul (√2 * √d)).fun_mul
      ((dC.sqrt pC.ne').fun_inv (Real.sqrt_pos.2 pC).ne')).congr_deriv ?_
    have q1 := Real.sq_sqrt pC.le
    have := Real.sqrt_pos.2 pC
    nth_rw 5 [← q1]
    generalize √(c + d * t ^ 2) = X at *
    field_simp
    rw [q1]; ring
  have hS : 1 - 2⁻¹ * Real.sin (Real.arcsin (√2 * √d * t * (√(c + d * t ^ 2))⁻¹)) ^ 2 =
      c / (c + d * t ^ 2) := by
    rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds, hw]; field_simp; ring
  refine ⟨by ell_dom h, ?_⟩
  refine ((ampF (g := fun v => Real.arcsin (√2 * √d * v * (√(c + d * v ^ 2))⁻¹)) hdm.self_of_nhds
    (hasDerivAt_arcsin_of_sq dw (hw t) (by rw [e1]; positivity)) hS).const_mul _).congr_deriv ?_
  have pac : 0 < a / c := by positivity
  rw [e1, Real.sqrt_div hc.le, Real.sqrt_div pA.le, Real.sqrt_mul pac.le, Real.sqrt_div ha.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have q1 := Real.sq_sqrt pC.le
  have q2 := Real.sq_sqrt hc.le
  have := Real.sqrt_pos.2 pC
  have := Real.sqrt_pos.2 pA
  have := Real.sqrt_pos.2 hc
  have := Real.sqrt_pos.2 ha
  generalize √(c + d * t ^ 2) = X at *
  generalize √(c - d * t ^ 2) = Y at *
  generalize √c = Z at *
  generalize √a = W at *
  rw [← q1, ← q2]
  field_simp

end

end OSR.Rubi.S1_1_2_3
