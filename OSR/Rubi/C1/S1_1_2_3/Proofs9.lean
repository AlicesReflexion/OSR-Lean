module

public import OSR.Toolkit.Elliptic
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C1.S1_1_2_3.Stated3
public import OSR.Rubi.C1.S1_1_2_3.Stated4
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitRoots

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
  obtain ⟨hbc, ha, ⟨-, hd⟩, b0, -, hc⟩ := hcs
  have hd := pos_of_sqrt_ne hd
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

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- RUBI 1.1.2.3 #25 where `(c + d x²)/c` is off the cut of the square root, in any interpretation
with these laws. With `y = d x²/c`, the result needs only `√((1 - y)/(1 + y)) = √(1 - y)/√(1 + y)`. -/
theorem rule8_near [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsF I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 →
      HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rule8.conditions, CondF I P env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule8.body)
    (hq : ∀ᶠ v in 𝓝 t, RootOK I ((env "c" + env "d" * v ^ 2) * (env "c")⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule8.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule8.result)
        (evalF I P (Function.update env "x" t) rule8.body) t := by
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbc, ha, ⟨hd, hd'⟩, b0, c0, d0⟩ := hcs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have h1' : I.lt 0 1 := by simpa using S.mul _ _ T.two_pos (S.inv _ T.two_pos)
  obtain ⟨o2d, -⟩ := RootOK.mul R S T.two_pos (RootOK.of_ne R hd hd')
  obtain ⟨o2ad, e1⟩ := RootOK.mul R S ha o2d
  rw [show a * (2 * d) = 2 * a * d by ring] at o2ad e1
  have q2 := R.sq _ o2d.1
  have k1 := o2d.ne R
  have k3 := (RootOK.of_pos R ha).ne R
  have eV : ∀ v, (c + d * v ^ 2) * c⁻¹ = 1 + d * v ^ 2 * c⁻¹ := fun v => by field_simp
  have eA : ∀ v, a + b * v ^ 2 = a * (1 - d * v ^ 2 * c⁻¹) := fun v => by
    field_simp; linear_combination v ^ 2 * hbc
  have h : ∀ᶠ v in 𝓝 t, RootOK I (c + d * v ^ 2) ∧ RootOK I (1 + d * v ^ 2 * c⁻¹) ∧
      RootOK I (1 - d * v ^ 2 * c⁻¹) ∧
      I.root (a + b * v ^ 2) 2 = I.root a 2 * I.root (1 - d * v ^ 2 * c⁻¹) 2 := by
    filter_upwards [h1, h2, h3, hq] with v g1 g2 g3 g4
    have g3 : I.root (a + b * v ^ 2) 2 * I.root (c + d * v ^ 2) 2 ≠ 0 :=
      K.ne_of_closed_neg_one (by simpa using g3)
    exact ⟨.of_ne R g2 (right_ne_zero_of_mul g3), eV v ▸ g4,
      RootOK.of_mul R ha (eA v) (.of_ne R g1 (left_ne_zero_of_mul g3))⟩
  have hw : ∀ v, RootOK I (c + d * v ^ 2) →
      (I.root (2 * d) 2 * v * (I.root (c + d * v ^ 2) 2)⁻¹) ^ 2 = 2 * d * v ^ 2 *
        (c + d * v ^ 2)⁻¹ :=
    fun v hv => by rw [mul_pow, mul_pow, inv_pow, q2, R.sq _ hv.1]
  have y0 : ∀ v, RootOK I (c + d * v ^ 2) → 1 + d * v ^ 2 * c⁻¹ ≠ 0 := fun v hv => by
    rw [← eV]; exact mul_ne_zero hv.2 (inv_ne_zero c0)
  have w1 : ∀ v, RootOK I (c + d * v ^ 2) →
      1 - (I.root (2 * d) 2 * v * (I.root (c + d * v ^ 2) 2)⁻¹) ^ 2 =
        (1 - d * v ^ 2 * c⁻¹) * (1 + d * v ^ 2 * c⁻¹)⁻¹ := fun v hv => by
    rw [hw v hv, ← eV]; have := hv.2; field_simp; ring
  have w2 : ∀ v, RootOK I (c + d * v ^ 2) →
      1 - 2⁻¹ * (I.root (2 * d) 2 * v * (I.root (c + d * v ^ 2) 2)⁻¹) ^ 2 =
        (1 + d * v ^ 2 * c⁻¹)⁻¹ := fun v hv => by
    rw [hw v hv, ← eV]; have := hv.2; field_simp; ring
  have o1 := h.mono fun v hv => T.div 1 (d * v ^ 2 * c⁻¹) h1' hv.2.2.1 hv.2.1
  have o2 := h.mono fun v hv => T.inv _ hv.2.1
  obtain ⟨hV, hY, hU, hA⟩ := h.self_of_nhds
  have dV : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c).congr_deriv (by simp; ring)
  have n1 := hV.ne R
  have n2 := hU.ne R
  have n3 := hY.ne R
  have hVs := R.sq _ hV.1
  have hYs := R.sq _ hY.1
  have rV : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2)
      (2⁻¹ * (I.root (c + d * t ^ 2) 2)⁻¹ * (2 * d * t)) t := by
    have := (Rt _ hV.1 hV.2).comp t dV
    exact this
  have dw := ((hasDerivAt_id' t).const_mul (I.root (2 * d) 2)).fun_mul (rV.fun_inv n1)
  obtain ⟨g1, g2, g3⟩ := C.arcsinF (m := 2⁻¹) ((h.and o1).mono fun v hv => by
    rw [w1 v hv.1.1]; exact hv.2.1) ((h.and o2).mono fun v hv => by
    rw [w2 v hv.1.1]; exact hv.2.1) dw
  refine ⟨⟨⟨o2ad.1, .inl (o2ad.ne R)⟩,
    ⟨⟨o2d.1, h2, h.mono fun v hv => .inl (hv.1.ne R)⟩, g1⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  rw [w1 t hV, w2 t hV, o1.self_of_nhds.2, o2.self_of_nhds.2, hA, e1]
  have hYs' : I.root (1 + d * t ^ 2 * c⁻¹) 2 ^ 2 * c = I.root (c + d * t ^ 2) 2 ^ 2 := by
    rw [hYs, hVs, ← eV]; field_simp
  generalize I.root (c + d * t ^ 2) 2 = X at *
  generalize I.root (1 + d * t ^ 2 * c⁻¹) 2 = Y at *
  generalize I.root (1 - d * t ^ 2 * c⁻¹) 2 = Z at *
  generalize I.root (2 * d) 2 = q at *
  generalize I.root a 2 = k at *
  field_simp
  linear_combination Y ^ 2 * hVs + hYs'

theorem rule8_thin (E₀ : Ext ℂ) : CutThin (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) "x"
    rule8.conditions rule8.body rule8.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E₀
  have b0 : env "b" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "b") (.int 0)) (by simp [rule8])
  have c0 : env "c" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "c") (.int 0)) (by simp [rule8])
  have d0 : env "d" ≠ 0 := by simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "d") (.int 0)) (by simp [rule8])
  simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF, c0], .inl (quadratic_varies (A := 1)
    (mul_ne_zero d0 (inv_ne_zero c0)) fun v => by
      simp [evalF, K.pow_two, K.pow_neg_one]; field_simp)⟩

/-- RUBI 1.1.2.3 #25, over ℂ, off the cut of the elliptic integral. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule8]) ellipticF_supported_complex
    (fun E₀ _ => rule8_thin E₀) fun E₀ hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E₀
  refine rule8_near K (EllipticRoot.complex E₀) (EllipticCalc.complex E₀) (PosCalc.complex E₀)
    (SlitCalc.complex E₀) (ReadsF.complex hE) InvCalc.complex.root env t hcs hF (hC.mono fun v hv => ?_)
  have hv := hv _ (by simp only [rule8]; exact List.mem_cons_self)
  simp [evalF, K.pow_two, K.pow_neg_one] at hv
  exact rootOK_complex.2 hv

theorem rule8_implied (E₀ : Ext ℂ) (env : String → ℂ) (hcs : ∀ c ∈ rule8_nondegenerate.conditions,
    CondF (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) env c) :
    ∀ c ∈ rule8.conditions, CondF (Interp.complex.withExt E₀) (PowerExt.complexWith E₀) env c := by
  intro c hc
  simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  case inr.inr.inr.inr.inr =>
    have h := hcs (.ne (.app2 .root (.var "d") (.int 2)) (.int 0)) (by simp [rule8_nondegenerate])
    simp [CondF, DefinedF, evalF] at h ⊢
    rintro h0
    exact h.2 (by simp [h0, Interp.withExt, Interp.complex, FnC.sqrt])
  all_goals exact hcs _ (by simp [rule8_nondegenerate])

/-- RUBI 1.1.2.3 #25, over ℂ: `ln c` has a value for every `c ≠ 0`. -/
theorem rule8_nondegenerate_v2fractional_complex : CRule.HoldsFX rule8_nondegenerate.heads
    rule8_nondegenerate .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule8_nondegenerate]) ellipticF_supported_complex
    (fun E₀ _ => cutThin_of_implied (rule8_implied E₀) (rule8_thin E₀)) fun E₀ hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E₀
  refine rule8_near K (EllipticRoot.complex E₀) (EllipticCalc.complex E₀) (PosCalc.complex E₀)
    (SlitCalc.complex E₀) (ReadsF.complex hE) InvCalc.complex.root env t (rule8_implied E₀ env hcs) hF
    (hC.mono fun v hv => ?_)
  have hv := hv _ (by simp only [rule8_nondegenerate]; exact List.mem_cons_self)
  simp [evalF, K.pow_two, K.pow_neg_one] at hv
  exact rootOK_complex.2 hv

/-- RUBI 1.1.2.3 #61, in any interpretation with these laws. -/
theorem rule49_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P) (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsE I E DE)
      (Rs : RootSub I)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 →
      HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u) :
    AntiderivHoldsUnderF I P "x" rule49.conditions rule49.body rule49.result := by
  intro env hcs t hF
  -- `d/c > 0` is not used
  simp [rule49, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom, K.pow_neg_one,
      K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hab, ha, hc, b0, d0⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have c0 := (R.pos _ hc).2
  have two := (R.pos 2 T.two_pos).2
  have na := R.neg_pos _ ha
  have a0 : a ≠ 0 := neg_ne_zero.1 (R.pos _ na).2
  have hac := S.mul _ _ na (S.inv _ hc)
  have h2c := S.mul _ _ T.two_pos hc
  have eA : ∀ v, a + b * v ^ 2 = -a * c⁻¹ * (c + d * v ^ 2 - 2 * c) := fun v => by
    field_simp; linear_combination v ^ 2 * hab
  have h : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ RootOK I (c + d * v ^ 2) ∧ RootOK I (d * v ^ 2) ∧
      RootOK I (c + d * v ^ 2 - 2 * c) ∧ I.root (a + b * v ^ 2) 2 =
        I.root (-a * c⁻¹) 2 * I.root (c + d * v ^ 2 - 2 * c) 2 := by
    filter_upwards [h1.eventually_nhds, h2, h3] with v g1 g2 g3
    have v0 : v ≠ 0 := by
      rintro rfl
      exact T.neg _ ha (by simpa using g1.self_of_nhds)
    have gA : RootOK I (a + b * v ^ 2) := ⟨g1.self_of_nhds,
      R.radicand_ne (f := fun v => a + b * v ^ 2) (f' := b * (2 * v))
        ((((hasStrictDerivAt_id v).fun_pow 2).const_mul b).const_add a |>.congr_deriv (by simp))
        (mul_ne_zero b0 (mul_ne_zero two v0)) g1⟩
    obtain ⟨g4, g5⟩ := RootOK.of_mul R hac (eA v) gA
    refine ⟨v0, .of_ne R g2 (K.ne_of_closed_neg_one (by simpa using g3)), ?_, g4, g5⟩
    have := T.add _ _ hc g4
    rwa [show c + d * v ^ 2 - 2 * c + c = d * v ^ 2 by ring] at this
  have qc := R.sq _ (R.pos _ h2c).1
  have hw : ∀ v, RootOK I (c + d * v ^ 2) →
      (I.root (2 * c) 2 * (I.root (c + d * v ^ 2) 2)⁻¹) ^ 2 = 2 * c * (c + d * v ^ 2)⁻¹ :=
    fun v hv => by rw [mul_pow, inv_pow, qc, R.sq _ hv.1]
  have o1 := h.mono fun v hv => Rs _ _ h2c hv.2.1 hv.2.2.2.1
  have o2 := h.mono fun v hv => Rs _ c hc hv.2.1 (by rw [add_sub_cancel_left]; exact hv.2.2.1)
  obtain ⟨t0, hC, hD, hU, hA⟩ := h.self_of_nhds
  have dC : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c).congr_deriv (by simp; ring)
  have dA : HasDerivAt (fun v => a + b * v ^ 2) (2 * b * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).congr_deriv (by simp; ring)
  have dD : HasDerivAt (fun v => d * v ^ 2) (2 * d * t) t :=
    (((hasDerivAt_id' t).fun_pow 2).const_mul d).congr_deriv (by simp; ring)
  have n1 := hC.ne R
  have n2 := hU.ne R
  have n3 := hD.ne R
  have n4 := (RootOK.of_pos R hac).ne R
  have hA' : RootOK I (a + b * t ^ 2) := by rw [eA]; exact (RootOK.mul R S hac hU).1
  have rC : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2)
      (2⁻¹ * (I.root (c + d * t ^ 2) 2)⁻¹ * (2 * d * t)) t := by
    have := (Rt _ hC.1 hC.2).comp t dC
    exact this
  have rA : HasDerivAt (fun v => I.root (a + b * v ^ 2) 2)
      (2⁻¹ * (I.root (a + b * t ^ 2) 2)⁻¹ * (2 * b * t)) t := by
    have := (Rt _ hA'.1 hA'.2).comp t dA
    exact this
  have rD : HasDerivAt (fun v => I.root (d * v ^ 2) 2)
      (2⁻¹ * (I.root (d * t ^ 2) 2)⁻¹ * (2 * d * t)) t := by
    have := (Rt _ hD.1 hD.2).comp t dD
    exact this
  have e2 : ∀ v, 1 - 2⁻¹ * (2 * c * (c + d * v ^ 2)⁻¹) = 1 - c * (c + d * v ^ 2)⁻¹ := fun v => by
    rw [mul_assoc, inv_mul_cancel_left₀ two]
  obtain ⟨g1, g2, g3⟩ := C.arcsinE (m := 2⁻¹) ((h.and o1).mono fun v hv => by
    rw [hw v hv.1.2.1]; exact hv.2.1) ((h.and o2).mono fun v hv => by
    rw [hw v hv.1.2.1, e2]; exact hv.2.1) ((rC.fun_inv n1).const_mul (I.root (2 * c) 2))
  have h2a : I.lt 0 (-(2 * a)) := by
    rw [show -(2 * a) = 2 * -a by ring]; exact S.mul _ _ T.two_pos na
  refine ⟨⟨⟨h1, h2, h3⟩, ⟨(R.pos _ h2a).1, h.mono fun v hv => hv.2.2.1.1,
    h.mono fun v hv => .inl (hv.2.2.1.ne R)⟩, ⟨⟨(R.pos _ h2c).1, h2, h3⟩, g1⟩, g2⟩,
    ((((hasDerivAt_id' t).fun_mul rA).fun_mul (rC.fun_inv n1)).fun_add
      ((((hasDerivAt_id' t).const_mul (I.root (-(2 * a)) 2)).fun_mul (rD.fun_inv n3)).fun_mul
        g3)).congr_deriv ?_⟩
  have e3 : I.root (-(2 * a)) 2 = I.root (-a * c⁻¹) 2 * I.root (2 * c) 2 := by
    rw [← root_mul_pos R S hac h2c]; congr 1; field_simp
  rw [hw t hC, e2, o1.self_of_nhds.2, o2.self_of_nhds.2, add_sub_cancel_left, e3]
  have sC := R.sq _ hC.1
  have sD := R.sq _ hD.1
  have sA := R.sq _ hA'.1
  have sU := R.sq _ hU.1
  have sa := R.sq _ (R.pos _ hac).1
  rw [hA] at sA ⊢
  generalize I.root (c + d * t ^ 2) 2 = X at *
  generalize I.root (d * t ^ 2) 2 = Y at *
  generalize I.root (c + d * t ^ 2 - 2 * c) 2 = U at *
  generalize I.root (-a * c⁻¹) 2 = k at *
  generalize I.root (2 * c) 2 = l at *
  have sa' : k ^ 2 * c = -a := by rw [sa]; field_simp
  have hb : b = k ^ 2 * d := by
    have : c * (b - k ^ 2 * d) = 0 := by linear_combination hab - d * sa'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left c0)
  have eE : k * l * 1 * Y⁻¹ + k * l * t * (-(2⁻¹ * Y⁻¹ * (2 * d * t)) / Y ^ 2) = 0 := by
    field_simp
    linear_combination k * l * sD
  rw [eE, zero_mul, zero_add, hb]
  field_simp
  linear_combination d * t ^ 2 * (sC - sU - qc)

/-- RUBI 1.1.2.3 #61, over ℂ. -/
theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule49_slit_holdsF (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (PosCalc.complex E) (SlitCalc.complex E)
    (ReadsE.complex hE) (RootSub.complex E) InvCalc.complex.root⟩

end slit

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem sin_arctan_sq_complex {y : ℂ} (h : 1 + y ^ 2 ≠ 0) :
    Complex.sin (Complex.arctan y) ^ 2 = y ^ 2 * (1 + y ^ 2)⁻¹ := by
  have h1 : y ≠ Complex.I := fun e => h (by rw [e, Complex.I_sq]; ring)
  have h2 : y ≠ -Complex.I := fun e => h (by rw [e, neg_sq, Complex.I_sq]; ring)
  have ht := Complex.tan_arctan h1 h2
  have h0 : Complex.cos (Complex.arctan y) ≠ 0 := fun h0 => by
    have hy : y = 0 := by rw [← ht, Complex.tan, h0, div_zero]
    rw [hy, show Complex.arctan 0 = 0 by simpa using (Complex.ofReal_arctan 0).symm,
      Complex.cos_zero] at h0
    exact one_ne_zero h0
  have hs : Complex.sin (Complex.arctan y) = y * Complex.cos (Complex.arctan y) := by
    nth_rw 2 [← ht]
    exact (Complex.tan_mul_cos h0).symm
  have hp := Complex.sin_sq_add_cos_sq (Complex.arctan y)
  rw [eq_mul_inv_iff_mul_eq₀ h]
  rw [hs] at hp ⊢
  linear_combination y ^ 2 * hp

/-- `√A/(√C √(c A/(a C)))` is locally constant. -/
theorem hasDerivAt_root_ratio {α γ ω : ℂ → ℂ} {a c k A' C' t : ℂ} (ha : a ≠ 0) (hk : k ≠ 0)
    (hα : α t ≠ 0) (hγ : γ t ≠ 0) (hω : ω t ≠ 0)
    (hw : ω t ^ 2 = c * α t ^ 2 * (a * γ t ^ 2)⁻¹) (dα : HasDerivAt α (2⁻¹ * (α t)⁻¹ * A') t)
    (dγ : HasDerivAt γ (2⁻¹ * (γ t)⁻¹ * C') t)
    (dω : HasDerivAt ω (2⁻¹ * (ω t)⁻¹ * (c * (A' * γ t ^ 2 - α t ^ 2 * C') *
      (a * γ t ^ 4)⁻¹)) t) :
    HasDerivAt (fun v => α v * (k * γ v * ω v)⁻¹) 0 t := by
  refine (dα.fun_mul (((dγ.const_mul k).fun_mul dω).fun_inv
    (mul_ne_zero (mul_ne_zero hk hγ) hω))).congr_deriv ?_
  have h : 2⁻¹ * (α t)⁻¹ * A' * (k * γ t * ω t)⁻¹ + α t * (-(k * (2⁻¹ * (γ t)⁻¹ * C') * ω t +
      k * γ t * (2⁻¹ * (ω t)⁻¹ * (c * (A' * γ t ^ 2 - α t ^ 2 * C') * (a * γ t ^ 4)⁻¹))) /
        (k * γ t * ω t) ^ 2) = (A' * γ t ^ 2 - α t ^ 2 * C') *
          (ω t ^ 2 - c * α t ^ 2 * (a * γ t ^ 2)⁻¹) * (2 * k * α t * γ t ^ 3 * ω t ^ 3)⁻¹ := by
    field_simp
    ring
  rw [h, hw, sub_self, mul_zero, zero_mul]

/-- `rule43` over ℂ, off the branch cuts of the arctangent and of the last square root. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex := by
  refine ⟨by simp [Supported, rule43.heads, Heads.ellipticF], fun E hE => ?_⟩
  have K := PowerCalc.complexWith E
  have R := RootCalc.complex E
  have key : ∀ (env : String → ℂ) (v : ℂ), DefinedF (Interp.complex.withExt E)
      (PowerExt.complexWith E) (Function.update env "x" v) rule43.body →
      (Interp.complex.withExt E).rootDefined (env "a" + env "b" * v ^ 2) 2 ∧
      (Interp.complex.withExt E).rootDefined (env "c" + env "d" * v ^ 2) 2 ∧
      env "a" + env "b" * v ^ 2 ≠ 0 ∧ env "c" + env "d" * v ^ 2 ≠ 0 := fun env v hv => by
    simp only [rule43, DefinedF, evalF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Int.cast_ofNat, K.pow_two, true_and,
      Int.cast_neg, Int.cast_one] at hv
    have h0 := hv.2.elim (fun ⟨_, n, h, h'⟩ => h' (by
      have h := (intValue?_eq _ _).1 h
      have : n = -1 := by exact_mod_cast h.symm
      omega)) (K.ne_zero _ _)
    have hA := hv.1.1.2
    have hC := hv.1.2.2
    refine ⟨hA, hC, fun h => left_ne_zero_of_mul h0 ?_, fun h => right_ne_zero_of_mul h0 ?_⟩
    · have := R.sq _ hA
      rw [h] at this ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    · have := R.sq _ hC
      rw [h] at this ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨show CutThin _ _ "x" rule43.conditions rule43.body _ from
    CutThin.cons (cutThin_of_varies fun env hcs t hF e he => ?_) fun env hcs t hF => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    have hc := ne_of_condF hcs "c" (by simp [rule43])
    have hd := ne_of_condF hcs "d" (by simp [rule43])
    exact ⟨.of_forall fun v => by simp [DefinedF, evalF, hc],
      (((Varies.sq t).const_mul (mul_ne_zero hd (inv_ne_zero hc))).const_add 1).congr fun v => by
        simp [evalF, K.pow_two, K.pow_neg_one]⟩
  · have hCD : ∀ {env : String → ℂ} {t : ℂ}, env "a" ≠ 0 → (∀ᶠ v in 𝓝 t,
        DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v)
          (cutAway rule43.body [.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d")
            (.pow (.var "c") (.int (-1)))) (.pow (.var "x") (.int 2)))])) →
        (∀ᶠ v in 𝓝 t, env "c" + env "d" * v ^ 2 ≠ 0) ∧
        ∀ᶠ v in 𝓝 t, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" v) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a")
            (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.var "a")
              (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))
                (.int (-1)))) := fun {env t} ha hF => by
      have hC := hF.mono fun v hv => (key env v ((definedF_cutAway_complex _ _).1 hv).1).2.2.2
      exact ⟨hC, hC.mono fun v hv => by simp [DefinedF, evalF, K.pow_two, ha, hv]⟩
    have ha := ne_of_condF hcs "a" (by simp [rule43])
    obtain ⟨hC, hD⟩ := hCD ha hF
    by_cases h : env "b" * env "c" + -(env "a" * env "d") = 0
    · refine Eventually.frequently ?_
      filter_upwards [eventually_eventually_nhds.2 hF, eventually_eventually_nhds.2 hD,
        eventually_eventually_nhds.2 hC] with s h1 h2 h3
      filter_upwards [h1, h2, h3] with v h1 h2 h3
      refine (definedF_cutAway_complex _ _).2 ⟨h1, fun e he => ?_⟩
      obtain rfl := List.mem_singleton.1 he
      refine ⟨h2, ?_⟩
      have h4 : env "c" * (env "a" + env "b" * v ^ 2) * (env "a" * (env "c" + env "d" * v ^ 2))⁻¹
          = 1 := by
        rw [mul_inv_eq_one₀ (mul_ne_zero ha h3)]
        linear_combination v ^ 2 * h
      simp [evalF, K.pow_two, K.pow_neg_one, h4, -mul_inv_rev]
    · -- the same conditions and `b c ≠ a d`
      refine cutThin_of_varies (cs := .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0) :: rule43.conditions)
        (fun env hcs t hF e he => ?_) env
        (List.forall_mem_cons.2 ⟨by simpa [CondF, DefinedF, evalF] using h, hcs⟩) t hF
      obtain rfl := List.mem_singleton.1 he
      obtain ⟨h, hcs⟩ := List.forall_mem_cons.1 hcs
      have ha := ne_of_condF hcs "a" (by simp [rule43])
      have hc := ne_of_condF hcs "c" (by simp [rule43])
      obtain ⟨hC, hD⟩ := hCD ha hF
      exact ⟨hD, (Varies.quadratic_ratio ha hc (by simpa [CondF, DefinedF, evalF] using h)
        hC).congr fun v => by simp [evalF, K.pow_two, K.pow_neg_one]⟩
  · change AntiderivHoldsUnderF _ _ "x" rule43.conditions (cutAway rule43.body _) rule43.result
    refine antiderivHoldsUnderF_cutAway half_complex fun env hcs t hF => ?_
    have ha := ne_of_condF hcs "a" (by simp [rule43])
    have hc := ne_of_condF hcs "c" (by simp [rule43])
    have hd := ne_of_condF hcs "d" (by simp [rule43])
    have hb := ne_of_condF hcs "b" (by simp [rule43])
    have rF := ReadsF.complex hE
    have hdc : (Interp.complex.withExt E).rootDefined (env "d" * (env "c")⁻¹) 2 := by
      have := hcs (rule43.conditions[0]) (by simp [rule43])
      simp only [rule43, CondF, DefinedF, evalF, List.getElem_cons_zero, Int.cast_neg,
        Int.cast_one, K.pow_neg_one, Int.cast_zero] at this
      exact (R.pos _ this.2.2).1
    set r := (Interp.complex.withExt E).root (env "d" * (env "c")⁻¹) 2 with hr
    have hr2 : r ^ 2 = env "d" * (env "c")⁻¹ := R.sq _ hdc
    have hr0 : r ≠ 0 := fun h => mul_ne_zero hd (inv_ne_zero hc) (by rw [← hr2, h]; ring)
    let A := fun v : ℂ => env "a" + env "b" * v ^ 2
    let C := fun v : ℂ => env "c" + env "d" * v ^ 2
    let w := fun v : ℂ => env "c" * A v * (env "a" * C v)⁻¹
    let rt := fun u : ℂ => (Interp.complex.withExt E).root u 2
    have hall : ∀ᶠ v in 𝓝 t, ((Interp.complex.withExt E).rootDefined (A v) 2 ∧
        (Interp.complex.withExt E).rootDefined (C v) 2 ∧ A v ≠ 0 ∧ C v ≠ 0) ∧
        w v ∈ Complex.slitPlane ∧ 1 + (r * v) ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => by
      have h1 := (hv.2 _ (List.mem_pair.2 (.inl rfl))).2
      have h2 := (hv.2 _ (List.mem_pair.2 (.inr rfl))).2
      refine ⟨key env v hv.1, by simpa [evalF, K.pow_two, K.pow_neg_one, w, A, C] using h1, ?_⟩
      rw [mul_pow, hr2]
      simpa [evalF, K.pow_two, K.pow_neg_one] using h2
    have hsin : ∀ v, C v ≠ 0 → 1 + (r * v) ^ 2 ∈ Complex.slitPlane →
        1 - (1 + -1 * env "b" * env "c" * (env "a" * env "d")⁻¹) *
          Complex.sin (Complex.arctan (r * v)) ^ 2 = w v := fun v hCv hv => by
      have h0 := Complex.slitPlane_ne_zero hv
      have e : 1 + (r * v) ^ 2 = C v * (env "c")⁻¹ := by
        rw [mul_pow, hr2]; simp only [C]; field_simp
      rw [sin_arctan_sq_complex h0, e, mul_pow, hr2]
      simp only [w, A]
      have hCv' : env "c" + env "d" * v ^ 2 ≠ 0 := hCv
      simp only [C]
      field_simp
      ring
    have rdef : ∀ u ∈ Complex.slitPlane, (Interp.complex.withExt E).rootDefined u 2 := fun u hu => by
      exact ⟨(intValue?_eq _ _).2 (by norm_num), Or.inl hu⟩
    have dom : ∀ v, C v ≠ 0 → w v ∈ Complex.slitPlane → 1 + (r * v) ^ 2 ∈ Complex.slitPlane →
        Heads.ComplexEllipticFDomain (Complex.arctan (r * v))
          (1 + -1 * env "b" * env "c" * (env "a" * env "d")⁻¹) := fun v h1 h2 h3 => by
      refine ⟨(hsin v h1 h3).symm ▸ h2, fun h => absurd (add_eq_left.1 h) ?_⟩
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) hb) hc) (inv_ne_zero (mul_ne_zero ha hd))
    obtain ⟨⟨hA, hC, hA0, hC0⟩, hw, h1⟩ := hall.self_of_nhds
    have hw0 := Complex.slitPlane_ne_zero hw
    have sA : rt (A t) ^ 2 = A t := R.sq _ hA
    have sC : rt (C t) ^ 2 = C t := R.sq _ hC
    have sw : rt (w t) ^ 2 = w t := R.sq _ (rdef _ hw)
    have nz : ∀ {u : ℂ}, rt u ^ 2 = u → u ≠ 0 → rt u ≠ 0 := fun h h0 e => h0 (by rw [← h, e]; ring)
    have nA := nz sA hA0
    have nC := nz sC hC0
    have nw := nz sw hw0
    have dA : HasDerivAt A (env "b" * (2 * t)) t := by
      exact ((((hasDerivAt_id' t).fun_pow 2).const_mul (env "b")).const_add (env "a")).congr_deriv
        (by simp)
    have dC : HasDerivAt C (env "d" * (2 * t)) t := by
      exact ((((hasDerivAt_id' t).fun_pow 2).const_mul (env "d")).const_add (env "c")).congr_deriv
        (by simp)
    have dw : HasDerivAt w (env "c" * (env "b" * (2 * t) * C t - A t * (env "d" * (2 * t))) *
        (env "a" * C t ^ 2)⁻¹) t := by
      refine ((dA.const_mul (env "c")).fun_mul ((dC.const_mul (env "a")).fun_inv
        (mul_ne_zero ha hC0))).congr_deriv ?_
      field_simp
      ring
    have H0 := hasDerivAt_root_ratio (α := fun v => rt (A v)) (γ := fun v => rt (C v))
      (ω := fun v => rt (w v)) (k := env "a" * r) (c := env "c") ha (mul_ne_zero ha hr0) nA nC nw
      (by rw [sw, sA, sC]) ((R.deriv _ hA hA0).comp t dA) ((R.deriv _ hC hC0).comp t dC)
      (((R.deriv _ (rdef _ hw) hw0).comp t dw).congr_deriv (by
        simp only [rt] at sA sC ⊢
        rw [show rt (C t) ^ 4 = (rt (C t) ^ 2) ^ 2 by ring]
        simp only [rt]
        rw [sA, sC]))
    have H1 := (Heads.hasDerivAt_complexEllipticF (dom t hC0 hw h1)).comp t
      ((hasDerivAt_arctan_complex h1).comp t ((hasDerivAt_id' t).const_mul r))
    have hres : ∀ v, evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
        (Function.update env "x" v) rule43.result = rt (A v) * (env "a" * r * rt (C v) * rt (w v))⁻¹ *
          Heads.complexEllipticF (Complex.arctan (r * v))
            (1 + -1 * env "b" * env "c" * (env "a" * env "d")⁻¹) := fun v => by
      simp only [rule43, evalF, evalArgsF, rF.val, Function.update_self, ne_eq, String.reduceEq,
        not_false_eq_true, Function.update_of_ne, K.pow_two, K.pow_neg_one, Int.cast_ofNat,
        Int.cast_neg, Int.cast_one, ← hr]
      rfl
    refine ⟨hall.mono fun v hv => ?_, ?_⟩
    · obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hv
      have h7 := dom v h4 h5 h6
      have w1 : env "a" + env "b" * v ^ 2 ≠ 0 := h3
      have w2 : env "c" + env "d" * v ^ 2 ≠ 0 := h4
      have nz : ∀ {u : ℂ}, rt u ^ 2 = u → u ≠ 0 → rt u ≠ 0 := fun h h0 e =>
        h0 (by rw [← h, e]; ring)
      have w3 : (Interp.complex.withExt E).root (env "c" + env "d" * v ^ 2) 2 ≠ 0 :=
        nz (R.sq _ h2) h4
      have w4 : (Interp.complex.withExt E).rootDefined (env "c" * (env "a" + env "b" * v ^ 2) *
          (env "a" * (env "c" + env "d" * v ^ 2))⁻¹) 2 := rdef _ h5
      have w5 : (Interp.complex.withExt E).root (env "c" * (env "a" + env "b" * v ^ 2) *
          (env "a" * (env "c" + env "d" * v ^ 2))⁻¹) 2 ≠ 0 :=
        nz (R.sq _ w4) (Complex.slitPlane_ne_zero h5)
      have w6 : (Interp.complex.withExt E).arctanDefined (r * v) := by
        have h := Complex.slitPlane_ne_zero h6
        constructor <;> intro h' <;> rw [h'] at h <;> simp at h
      have w8 : (Interp.complex.withExt E).rootDefined (env "a" + env "b" * v ^ 2) 2 := h1
      have w9 : (Interp.complex.withExt E).rootDefined (env "c" + env "d" * v ^ 2) 2 := h2
      have h7' : Heads.ComplexEllipticFDomain ((Interp.complex.withExt E).arctan (r * v))
        (1 + -(env "b" * env "c" * (env "a" * env "d")⁻¹)) := by
        rw [show 1 + -(env "b" * env "c" * (env "a" * env "d")⁻¹) =
          1 + -1 * env "b" * env "c" * (env "a" * env "d")⁻¹ by ring]
        exact h7
      simp only [rule43, DefinedF, DefinedArgsF, evalF, evalArgsF, rF.dom, Function.update_self,
        ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, K.pow_two,
        K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, ← hr]
      simp [Expr.closed, w1, w2, w3, w4, w5, w6, w8, w9, h7', hdc, ha, hc, hd, hr0, -mul_inv_rev]
    · refine ((H0.fun_mul H1).congr_deriv ?_).congr_of_eventuallyEq (.of_forall hres)
      have hb : evalF (Interp.complex.withExt E) (PowerExt.complexWith E)
          (Function.update env "x" t) rule43.body = (rt (A t) * rt (C t))⁻¹ := by
        simp [rule43, evalF, K.pow_two, K.pow_neg_one, rt, A, C]
      rw [hb, hsin t hC0 h1, zero_mul, zero_add]
      change _ * ((rt (w t))⁻¹ * ((1 + (r * t) ^ 2)⁻¹ * (r * 1))) = _
      have e1 : 1 + (r * t) ^ 2 = rt (C t) ^ 2 * (env "c")⁻¹ := by
        rw [sC, mul_pow, hr2]; simp only [C]; field_simp
      have e2 : rt (w t) ^ 2 = env "c" * rt (A t) ^ 2 * (env "a" * rt (C t) ^ 2)⁻¹ := by
        rw [sw, sA, sC]
      rw [e1]
      calc _ = rt (A t) * env "c" * (env "a" * rt (C t) ^ 3)⁻¹ * (rt (w t) ^ 2)⁻¹ := by field_simp
        _ = _ := by rw [e2]; field_simp

end

end OSR.Rubi.S1_1_2_3
