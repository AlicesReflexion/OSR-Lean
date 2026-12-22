module

public import OSR.Rubi.C1.S1_2_2_3.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_2_2_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.2.2.3 #86, over ℝ. -/
theorem rule48_v2fractional_real :
    CRule.HoldsFX rule48.heads rule48 .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule48, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * c * t ^ 3) t := by
    rw [show A = fun v => a + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, d0, e0, a0, c0, -, hed⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_of_neg_one_real hv id)
  have pA := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hb : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have := hA t; nlinarith [sq_nonneg (t ^ 2)]
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := quarter_real (E := E) hba
  simp only [hqe] at *
  have hm : (2⁻¹ : ℝ) < 1 := by norm_num
  have hc : c = a * q ^ 4 := by rw [hq4]; field_simp
  have ee : ∀ v, A v = a * ((1 + (q * v) ^ 2) ^ 2 - 4 * 2⁻¹ * (q * v) ^ 2) := fun v => by
    rw [← hA, hc]; ring
  have hs := h.mono fun v hv => (two_arctan_factor (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (2 * Real.arctan (q * v)) 2⁻¹ :=
    .of_forall fun v => .inr (Heads.realEllipticDomain_of_lt_one hm _)
  have hc' : c = a * q ^ 4 := by rw [hq4]; field_simp
  have he : e = -d * q ^ 2 := by linear_combination hed
  refine ⟨by ell_dom h, ?_⟩
  have dP : HasDerivAt (fun v => 1 + q ^ 2 * v ^ 2) (2 * q ^ 2 * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (q ^ 2)).const_add 1).congr_deriv (by simp; ring)
  have pP : 0 < 1 + q ^ 2 * t ^ 2 := by positivity
  refine ((((((hasDerivAt_id' t).fun_mul (dA.sqrt pA.ne')).fun_mul
      (dP.fun_inv pP.ne')).const_mul (-(d * a⁻¹))).fun_add
    ((two_arctan_E ha pA (ee t)).const_mul (d * (√a * q)⁻¹))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(two_arctan_factor ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · have q1 := Real.sq_sqrt pA.le
    have q2 := Real.sq_sqrt ha.le
    have := Real.sqrt_pos.2 pA
    have s0 := Real.sqrt_pos.2 ha
    rw [he]
    generalize √(A t) = X at *
    generalize √a = s at *
    rw [← q2, mul_pow]
    field_simp
    rw [q1, ← hA, hc', q2]
    ring

/-- RUBI 1.2.2.3 #85 for `b² < 4 a c` or `b/a > 0`, over ℝ. -/
theorem rule47_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule47_nondegenerate.heads rule47_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule47_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, ⟨-, hba⟩, d0, e0, a0, b0, c0, ⟨-, hed⟩, hdb⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_of_neg_one_real hv id)
  have pA := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hc : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have hAt := hA t
    rcases hdb with h | ⟨-, h⟩
    · nlinarith [sq_nonneg (2 * a + b * t ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg t),
        mul_pos_of_neg_of_neg ha (show a < 0 from ha), mul_neg_of_neg_of_pos ha pA,
        mul_nonneg (show 0 ≤ 4 * a * c - b ^ 2 by linarith) (sq_nonneg (t ^ 2))]
    · have hb : b < 0 := by
        have := mul_neg_of_pos_of_neg h ha
        rwa [inv_mul_cancel_right₀ a0] at this
      have := mul_nonneg_of_nonpos_of_nonpos hb.le (neg_nonpos.2 (sq_nonneg t))
      have := mul_nonneg_of_nonpos_of_nonpos hc.le (neg_nonpos.2 (sq_nonneg (t ^ 2)))
      nlinarith
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := quarter_real (E := E) hba
  simp only [hqe] at *
  obtain ⟨hm, ee⟩ := quartic_param (b := b) hq4 hq ha (by
    rcases hdb with h | ⟨-, h⟩
    · left; linarith
    · right
      have := mul_pos h ha
      rwa [inv_mul_cancel_right₀ a0] at this)
  replace ee : ∀ v, A v = _ := fun v => (hA v).symm.trans (ee v)
  have hs := h.mono fun v hv => (two_arctan_factor (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (2 * Real.arctan (q * v)) (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) :=
    .of_forall fun v => .inr (Heads.realEllipticDomain_of_lt_one hm _)
  have hc' : c = a * q ^ 4 := by rw [hq4]; field_simp
  have he : e = -d * q ^ 2 := by linear_combination hed
  refine ⟨by ell_dom h, ?_⟩
  have dP : HasDerivAt (fun v => 1 + q ^ 2 * v ^ 2) (2 * q ^ 2 * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul (q ^ 2)).const_add 1).congr_deriv (by simp; ring)
  have pP : 0 < 1 + q ^ 2 * t ^ 2 := by positivity
  refine ((((((hasDerivAt_id' t).fun_mul (dA.sqrt pA.ne')).fun_mul
      (dP.fun_inv pP.ne')).const_mul (-(d * a⁻¹))).fun_add
    ((two_arctan_E ha pA (ee t)).const_mul (d * (√a * q)⁻¹))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(two_arctan_factor ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · have q1 := Real.sq_sqrt pA.le
    have q2 := Real.sq_sqrt ha.le
    have := Real.sqrt_pos.2 pA
    have s0 := Real.sqrt_pos.2 ha
    rw [he]
    generalize √(A t) = X at *
    generalize √a = s at *
    rw [← q2, mul_pow]
    field_simp
    rw [q1, ← hA, hc', q2]
    ring

/-- RUBI 1.2.2.3 #45 for `e < 0` and `b d > 4 a e`, over ℝ. -/
theorem rule102_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule102_nondegenerate.heads rule102_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule102_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hd, -, b0, c0, he0, hbd⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < d + e * v ^ 2 := by
    exact h2.mono fun v hv => by
      have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
      exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), pos_of_sqrt_ne (left_ne_zero_of_mul this)⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by
    have := mul_neg_of_neg_of_pos he0 (inv_pos.2 hd)
    linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  subst he
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left hd.ne']
  have hm : b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) < 1 := by
    rw [show b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) = -b / (4 * a * k) by field_simp,
      div_lt_one (by positivity)]
    have : 0 < d * (b + 4 * a * k) := by linarith
    linarith [pos_of_mul_pos_right this hd.le]
  have hq2 := Real.sq_sqrt hk0.le
  have hq := Real.sqrt_pos.2 hk0
  have hD : ∀ v, d + -k * d * v ^ 2 = d * (1 - (√k * v) ^ 2) := fun v => by rw [mul_pow, hq2]; ring
  have p1 : ∀ v, 0 < d + -k * d * v ^ 2 → 0 < 1 - (√k * v) ^ 2 := fun v hv => by
    rw [hD] at hv; exact pos_of_mul_pos_right hv hd.le
  simp only [hk, neg_neg] at *
  have hle := h.mono fun v hv => abs_le_of_sq (y := √k * v) rfl (p1 v hv.2).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  obtain ⟨pA, pD⟩ := h.self_of_nhds
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  have das := (hasDerivAt_arcsin_of_sq (w := fun v => √k * v) dq rfl (p1 t pD)).const_mul 2
  have hS : 1 - b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) * Real.sin (2 * Real.arcsin (√k * t)) ^ 2 =
      A t / a := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds,
      Real.cos_arcsin, Real.sq_sqrt (p1 t pD).le, mul_pow, hq2, ← hA, hc]
    field_simp
    ring
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arcsin (√k * v))
      (b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹))) := .of_forall fun v =>
    Heads.realEllipticDomain_of_lt_one hm _
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  refine ⟨by ell_dom h, ?_⟩
  refine ((ampF (g := fun v => 2 * Real.arcsin (√k * v)) hdm.self_of_nhds das hS).const_mul _).congr_deriv ?_
  rw [hD, Real.sqrt_mul hd.le, Real.sqrt_div pA.le]
  have := Real.sqrt_pos.2 (p1 t pD)
  have := Real.sqrt_pos.2 pA
  have q1 := Real.sq_sqrt ha.le
  have := Real.sqrt_pos.2 ha
  field_simp

/-- RUBI 1.2.2.3 #49 for `e < 0` and `b d > 4 a e`, over ℝ. -/
theorem rule106_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule106_nondegenerate.heads rule106_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule106_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hd, b0, c0, -, he0, hbd⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < d + e * v ^ 2 := by
    have hbd : 0 < b * d - 4 * a * e := by linarith
    exact h2.2.mono fun v hv => by
      have hv := pos_of_sqrt_ne (ne_of_neg_one_real hv id)
      refine ⟨?_, hv⟩
      have h3 : A v * d ^ 2 = a * (d + 2 * e * v ^ 2) ^ 2 +
          (b * d - 4 * a * e) * (v ^ 2 * (d + e * v ^ 2)) + 0 := by
        rw [← hA]; linear_combination d * v ^ 4 * hab
      have h4 : 0 < A v * d ^ 2 := by
        rw [h3]
        rcases eq_or_ne v 0 with rfl | h0
        · simp; positivity
        · positivity
      exact pos_of_mul_pos_left h4 (sq_nonneg d)
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by
    have := mul_neg_of_neg_of_pos he0 (inv_pos.2 hd)
    linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  subst he
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left hd.ne']
  have hm : b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) < 1 := by
    rw [show b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) = -b / (4 * a * k) by field_simp,
      div_lt_one (by positivity)]
    have : 0 < d * (b + 4 * a * k) := by linarith
    linarith [pos_of_mul_pos_right this hd.le]
  have hq2 := Real.sq_sqrt hk0.le
  have hq := Real.sqrt_pos.2 hk0
  have hD : ∀ v, d + -k * d * v ^ 2 = d * (1 - (√k * v) ^ 2) := fun v => by rw [mul_pow, hq2]; ring
  have p1 : ∀ v, 0 < d + -k * d * v ^ 2 → 0 < 1 - (√k * v) ^ 2 := fun v hv => by
    rw [hD] at hv; exact pos_of_mul_pos_right hv hd.le
  simp only [hk, neg_neg] at *
  have hle := h.mono fun v hv => abs_le_of_sq (y := √k * v) rfl (p1 v hv.2).le
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  obtain ⟨pA, pD⟩ := h.self_of_nhds
  have dq : HasDerivAt (fun v => √k * v) √k t := by simpa using (hasDerivAt_id t).const_mul √k
  have das := (hasDerivAt_arcsin_of_sq (w := fun v => √k * v) dq rfl (p1 t pD)).const_mul 2
  have hS : 1 - b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹)) * Real.sin (2 * Real.arcsin (√k * t)) ^ 2 =
      A t / a := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds,
      Real.cos_arcsin, Real.sq_sqrt (p1 t pD).le, mul_pow, hq2, ← hA, hc]
    field_simp
    ring
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arcsin (√k * v))
      (b * d * ((-k * d)⁻¹ * (a⁻¹ * 4⁻¹))) := .of_forall fun v =>
    Heads.realEllipticDomain_of_lt_one hm _
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  refine ⟨by ell_dom h, ?_⟩
  refine ((ampE (g := fun v => 2 * Real.arcsin (√k * v)) das hS).const_mul _).congr_deriv ?_
  rw [hD, Real.sqrt_mul hd.le, Real.sqrt_div pA.le]
  have := Real.sqrt_pos.2 (p1 t pD)
  have := Real.sqrt_pos.2 pA
  have q1 := Real.sq_sqrt ha.le
  have := Real.sqrt_pos.2 ha
  field_simp

/-- RUBI 1.2.2.3 #100 for `b² < 4 a c` or `b/a > 0`, over ℝ. -/
theorem rule96_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule96_nondegenerate.heads rule96_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule96_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨-, -, hab, ⟨-, hed⟩, a0, b0, c0, d0, e0, hdb⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨q, hq, hq2⟩ : ∃ q, 0 < q ∧ √(e * d⁻¹) = q := ⟨_, Real.sqrt_pos.2 hed, rfl⟩
  have hqe : e * d⁻¹ = q ^ 2 := by rw [← hq2, Real.sq_sqrt hed.le]
  have he : e = q ^ 2 * d := by rw [← hqe]; field_simp
  have hq4 : q ^ 4 = c * a⁻¹ := by
    have : d ^ 2 * (c - a * q ^ 4) = 0 := by rw [he] at hab; linear_combination hab
    rw [sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by positivity))]; field_simp
  have hba : 0 < c * a⁻¹ := by rw [← hq4]; positivity
  have pA := h1.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hc : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have hAt := hA t
    rcases hdb with h | ⟨-, h⟩
    · have h4 : 4 * a * A t = (2 * a + b * t ^ 2) ^ 2 + (4 * a * c - b ^ 2) * (t ^ 2) ^ 2 := by
        rw [← hA]; ring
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
  replace ee : ∀ v, A v = _ := fun v => (hA v).symm.trans (ee v)
  have hc : c = a * q ^ 4 := by rw [hq4]; field_simp
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ d + e * v ^ 2 ≠ 0 := h2.mono fun v hv => by
    refine ⟨?_, fun h0 => ne_of_neg_one_real hv (pow_ne_zero 2) (by rw [h0]; ring)⟩
    rw [ee]
    have : (1 + (q * v) ^ 2) ^ 2 - 4 * (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) * (q * v) ^ 2 =
      (1 - (q * v) ^ 2) ^ 2 + 4 * (1 - (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)))) * (q * v) ^ 2 := by ring
    rw [this]
    have h3 : 0 < 1 - (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) := by linarith
    rcases eq_or_ne v 0 with rfl | h0
    · simpa using ha
    · positivity
  replace pA := h.self_of_nhds.1
  have hmm : (2 * c * d + -(b * e)) * (d⁻¹ * (c⁻¹ * 4⁻¹)) = 2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)) := by
    rw [he]; field_simp; ring
  simp only [hq2, hmm] at *
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain (2 * Real.arctan (q * v))
      (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) :=
    .of_forall fun v => .inr (Heads.realEllipticDomain_of_lt_one hm _)
  have hf : ∀ v, 0 < A v → 0 ≤ e ^ 2 * A v * (((d + e * v ^ 2) ^ 2)⁻¹ * c⁻¹) ∧
      √(e ^ 2 * A v * (((d + e * v ^ 2) ^ 2)⁻¹ * c⁻¹)) = √(A v) / (√a * (1 + q ^ 2 * v ^ 2)) :=
    fun v hv => by
      have h5 := two_arctan_factor (q := q) (t := v) ha hv
      have : e ^ 2 * A v * (((d + e * v ^ 2) ^ 2)⁻¹ * c⁻¹) =
          A v * (((1 + q ^ 2 * v ^ 2) ^ 2)⁻¹ * a⁻¹) := by
        rw [he, hc, show d + q ^ 2 * d * v ^ 2 = d * (1 + q ^ 2 * v ^ 2) by ring]
        field_simp
      rwa [this]
  have hs := h.mono fun v hv => (hf v hv.1).1
  refine ⟨by ell_dom h, ?_⟩
  refine (((two_arctan_E ha pA (ee t)).const_mul (c / (√a * q * 2 * e ^ 2))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(hf v hv.1).2, show d + e * v ^ 2 = d * (1 + q ^ 2 * v ^ 2) by rw [he]; ring]
    have := Real.sqrt_pos.2 hv.1
    field_simp
  · rw [he, hc, mul_pow, show d + q ^ 2 * d * t ^ 2 = d * (1 + q ^ 2 * t ^ 2) by ring]
    have q2 := Real.sq_sqrt ha.le
    field_simp
    rw [q2]

/-- RUBI 1.2.2.3 #83 for `a > 0` and `c < 0`, over ℝ. -/
theorem rule45_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule45_nondegenerate.heads rule45_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule45_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, d0, e0, a0, b0, c0, ⟨-, hs0⟩, ⟨-, hed⟩, ha, hc0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_of_neg_one_real hv id)
  have pA := h.self_of_nhds
  have hr2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + -(4 * a * c) by linarith)
  have hr := Real.sqrt_pos.2 (show 0 < b ^ 2 + -(4 * a * c) by linarith)
  generalize √(b ^ 2 + -(4 * a * c)) = r at *
  obtain ⟨p, hp⟩ : ∃ p, b + r = 2 * a * p := ⟨(b + r) / (2 * a), by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n, b + -r = 2 * a * n := ⟨(b + -r) / (2 * a), by field_simp⟩
  have hrn : r = a * (p - n) := by linear_combination (hp - hn) / 2
  have hb : b = a * (p + n) := by linear_combination (hp + hn) / 2
  have hc : c = a * (p * n) := by
    have : 4 * a * (c - a * (p * n)) = 0 := by rw [hrn, hb] at hr2; linear_combination hr2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by simp [a0])
    · linarith
  have eA : ∀ v, A v = a * ((1 + n * v ^ 2) * (1 + p * v ^ 2)) := fun v => by
    rw [← hA, hb, hc]; ring
  obtain ⟨n', hn'⟩ : ∃ n', n = -n' := ⟨-n, (neg_neg n).symm⟩
  subst hn'
  have hs : 0 < n' := by
    have : (b + -r) * a⁻¹ = -(2 * n') := by rw [hn]; field_simp
    rw [this] at hs0; linarith
  have hp0 : 0 < p := by
    rw [hc] at hc0
    have : 0 < a * n' * p := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  have hP : ∀ v, 0 < 1 + p * v ^ 2 := fun v => by positivity
  have hN : ∀ v, 0 < A v → 0 < 1 + -n' * v ^ 2 := fun v hv => by
    rw [eA] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv ha.le) (hP v).le
  have e0 : r + -b = 2 * a * n' := by linear_combination -hn
  have e1 : (2 * a * n') * (a⁻¹ * 2⁻¹) = n' := by field_simp
  have e2 : (2 * a * p) * (2 * a * -n')⁻¹ = -(p * n'⁻¹) := by field_simp
  have e3 : ∀ v, 1 + 2 * a * -n' * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + -n' * v ^ 2 := fun v => by field_simp
  have e4 : ∀ v, 1 + 2 * a * p * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + p * v ^ 2 := fun v => by field_simp
  simp only [hp, hn, e0, e1, e2, e3, e4] at *
  have hq2 := Real.sq_sqrt hs.le
  have hq := Real.sqrt_pos.2 hs
  have e5 : ∀ v, 1 - (√n' * v) ^ 2 = 1 + -n' * v ^ 2 := fun v => by rw [mul_pow, hq2]; ring
  have e6 : ∀ v, 1 - -(p * n'⁻¹) * (√n' * v) ^ 2 = 1 + p * v ^ 2 := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < 1 + -n' * v ^ 2 := h.mono fun v hv => ⟨hv, hN v hv⟩
  have hle := h.mono fun v hv => abs_le_of_sq (y := √n' * v) rfl (by rw [e5]; exact (hN v hv).le)
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arcsin (√n' * v)) (-(p * n'⁻¹)) :=
    hle.mono fun v hv => arcsin_dom hv.1 hv.2 (by rw [e6]; exact hP v)
  have dq : HasDerivAt (fun v => √n' * v) √n' t := by simpa using (hasDerivAt_id t).const_mul √n'
  have dF := ampE (g := fun v => Real.arcsin (√n' * v)) 
    (hasDerivAt_arcsin_of_sq (w := fun v => √n' * v) dq rfl (by rw [e5]; exact hN t pA))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds, e6])
  have hr' : r ^ 2 = b ^ 2 + -(4 * a * c) := hr2
  have hn0 : 2 * a * -n' ≠ 0 := by simp [a0, hs.ne']
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have he : e = p * d := by
    rw [hc] at hed
    have : 2 * a * n' * (e - p * d) = 0 := by linear_combination hed
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  refine ⟨by ell_dom h', ?_⟩
  refine ((dF.const_mul (e / (√n' * p * √a))).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    rw [eA, hc, Real.sqrt_mul ha.le, Real.sqrt_mul h1.le]
    have q1 := Real.sq_sqrt ha.le
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize √(1 + -n' * v ^ 2) = X at *
    generalize √a = W at *
    generalize √n' = Z at *
    rw [← q1, ← hq2]
    field_simp
  · rw [e5, eA, he, Real.sqrt_mul ha.le, Real.sqrt_mul (hN t pA).le,
      show d + p * d * t ^ 2 = d * (1 + p * t ^ 2) by ring]
    have q1 := Real.sq_sqrt (hP t).le
    have := Real.sqrt_pos.2 (hP t)
    have := Real.sqrt_pos.2 (hN t pA)
    generalize √(1 + p * t ^ 2) = X at *
    rw [← q1]
    field_simp

end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- RUBI 1.2.2.3 #83 for `a > 0` and `c < 0`, in any interpretation with these laws. -/
theorem rule45_nondegenerate_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P)
    (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsE I E DE) :
    AntiderivHoldsUnderF I P "x" rule45_nondegenerate.conditions rule45_nondegenerate.body
      rule45_nondegenerate.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule45_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hd, d0, e0, a0, b0, c0, ⟨-, hs⟩, ⟨-, hed⟩, ha, hc⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨n, p, hn, hp, e1, e2, e3, e4, eA⟩ := T.quartic R S hd hs ha hc
  have hD := (R.pos _ hd).1
  have n0 := (R.pos _ hn).2
  have p0 := (R.pos _ hp).2
  have h : ∀ᶠ v in 𝓝 t, RootOK I (1 - n * v ^ 2) ∧ RootOK I (1 + p * v ^ 2) ∧
      I.root (a + b * v ^ 2 + c * v ^ 4) 2 =
        I.root a 2 * (I.root (1 - n * v ^ 2) 2 * I.root (1 + p * v ^ 2) 2) := by
    filter_upwards [h1, h2] with v g1 g2
    obtain ⟨g3, g4⟩ := RootOK.of_mul R ha (eA v)
      (.of_ne R g1 (K.ne_of_closed_neg_one (by simpa using g2)))
    obtain ⟨g5, g6, g7⟩ := T.mul n p _ hn hp g3
    exact ⟨g5, g6, by rw [g4, g7]⟩
  generalize I.root (b ^ 2 + -(4 * a * c)) 2 = r at *
  have e5 : 2 * a * n * (a⁻¹ * 2⁻¹) = n := by field_simp
  have e6 : ∀ v, 1 + -(2 * a * n) * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 - n * v ^ 2 := fun v => by
    field_simp; ring
  have e7 : ∀ v, 1 + 2 * a * p * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + p * v ^ 2 := fun v => by field_simp
  have e8 : 2 * a * n ≠ 0 := by simp [a0, n0]
  simp only [e1, e2, e3, e5, e6, e7]
  have hq := R.sq _ (R.pos _ hn).1
  have k1 := (RootOK.of_pos R hn).ne R
  have k2 := (RootOK.of_pos R ha).ne R
  have w1 : ∀ v, 1 - (I.root n 2 * v) ^ 2 = 1 - n * v ^ 2 := fun v => by rw [mul_pow, hq]
  have w2 : ∀ v, 1 - 2 * a * p * (-(2 * a * n))⁻¹ * (I.root n 2 * v) ^ 2 = 1 + p * v ^ 2 := fun v =>
      by
    rw [mul_pow, hq]; field_simp; ring
  obtain ⟨g1, g2, g3⟩ := C.arcsinE (w := fun v => I.root n 2 * v) (t := t)
    (m := 2 * a * p * (-(2 * a * n))⁻¹) (h.mono fun v hv => by rw [w1]; exact hv.1)
    (h.mono fun v hv => by rw [w2]; exact hv.2.1)
    ((hasDerivAt_id' t).const_mul (I.root n 2))
  rw [w1, w2] at g3
  obtain ⟨o1, o2, o3⟩ := h.self_of_nhds
  have m1 := o1.ne R
  have m2 := o2.ne R
  have h1' := h.mono fun v hv => hv.1.1
  have h2' := h.mono fun v hv => hv.2.1.1
  have hn1 := (R.pos _ hn).1
  have h3 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2 + c * v ^ 4) 2 ≠ 0 := h.mono fun v hv => by
    rw [hv.2.2]; exact mul_ne_zero k2 (mul_ne_zero (hv.1.ne R) (hv.2.1.ne R))
  have he : e = p * d := by
    have h2 := (R.pos 2 T.two_pos).2
    rw [e2, e4] at hed
    have : 2 * (a * n) * (e - p * d) = 0 := by linear_combination hed
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 (mul_ne_zero a0 n0)))
  have ea := R.sq _ (R.pos _ ha).1
  have H := And.intro hD (Or.inl a0 : ¬a = 0 ∨ P.powDefined (2 * a) (-1))
  refine ⟨⟨⟨⟨⟨⟨H, hn1⟩, H, h1'⟩, H, h2'⟩, h1, h3.mono fun v hv => .inl ⟨c0, hv⟩⟩,
    ⟨⟨⟨H, hn1⟩, g1⟩, hD, .inl (neg_ne_zero.2 e8)⟩, g2⟩,
    ((g3.const_mul (d * (I.root a 2)⁻¹ * (I.root n 2)⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_⟩
  · have := hv.1.ne R
    have := hv.2.1.ne R
    dsimp only
    rw [hv.2.2, he, e4]
    generalize I.root (1 - n * v ^ 2) 2 = X at *
    generalize I.root (1 + p * v ^ 2) 2 = Y at *
    generalize I.root n 2 = N at *
    rw [← hq]
    field_simp
  · rw [o3, he, show d + p * d * t ^ 2 = d * (1 + p * t ^ 2) by ring]
    nth_rw 2 [← R.sq _ o2.1]
    field_simp

/-- RUBI 1.2.2.3 #83 for `a > 0` and `c < 0`, over ℂ. -/
theorem rule45_nondegenerate_v2fractional_complex : CRule.HoldsFX rule45_nondegenerate.heads
    rule45_nondegenerate .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule45_nondegenerate_slit_holdsF
    (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (PosCalc.complex E) (SlitCalc.complex E)
    (ReadsE.complex hE)⟩

/-- RUBI 1.2.2.3 #45 for `e < 0` and `b d > 4 a e`, in any interpretation with these laws. -/
theorem rule102_nondegenerate_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P)
    (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsF I F DF)
    (hf : ∀ m, m ≠ 1 → FullF I DF m) :
    AntiderivHoldsUnderF I P "x" rule102_nondegenerate.conditions rule102_nondegenerate.body
      rule102_nondegenerate.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule102_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hab, ha, hd, e0, b0, c0, he, hbd⟩ := hcs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have d0 := (R.pos _ hd).2
  have h2' := (R.pos 2 T.two_pos).2
  have hk : I.lt 0 (-(e * d⁻¹)) := by
    rw [← neg_mul]; exact S.mul _ _ (R.neg_pos _ he) (S.inv _ hd)
  generalize hk' : -(e * d⁻¹) = k at *
  have hek : e = -(k * d) := by rw [← hk']; field_simp
  subst hek
  have k0 := (R.pos _ hk).2
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linear_combination (mul_eq_zero.1 this).resolve_left d0
  have hbd := (R.pos _ hbd).2
  have hm : b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) ≠ 1 := fun hm => hbd (by
    field_simp at hm; linear_combination -d * hm)
  have hq := R.sq _ (R.pos _ hk).1
  have eD : ∀ v, d + -(k * d) * v ^ 2 = d * (1 - (I.root k 2 * v) ^ 2) := fun v => by
    rw [mul_pow, hq]; ring
  have h : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v ^ 2 + c * v ^ 4) ∧ RootOK I (d + -(k * d) * v ^ 2) := by
    filter_upwards [h1, h2, h3] with v g1 g2 g3
    have g3 : I.root (d + -(k * d) * v ^ 2) 2 * I.root (a + b * v ^ 2 + c * v ^ 4) 2 ≠ 0 :=
      K.ne_of_closed_neg_one (by simpa using g3)
    exact ⟨.of_ne R g2 (right_ne_zero_of_mul g3), .of_ne R g1 (left_ne_zero_of_mul g3)⟩
  have eS : ∀ v, RootOK I (d + -(k * d) * v ^ 2) →
      1 - b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) * I.sin (2 * I.fn .arcsin (I.root k 2 * v)) ^ 2 =
        a⁻¹ * (a + b * v ^ 2 + c * v ^ 4) := fun v hv => by
    obtain ⟨g1, -⟩ := C.arcsin _ (RootOK.of_mul R hd (eD v) hv).1.1 (RootOK.of_mul R hd
        (eD v) hv).1.2
    have hs := C.sin_arcsin _ g1
    have hc2 := C.sq (I.fn .arcsin (I.root k 2 * v))
    rw [hs, mul_pow, hq] at hc2
    have : I.cos (I.fn .arcsin (I.root k 2 * v)) ^ 2 = 1 - k * v ^ 2 := by linear_combination hc2
    rw [T.sin_two, hs, mul_pow, mul_pow, mul_pow, this, hq, hc]
    field_simp; ring
  have h5 := h.mono fun v hv => RootOK.mul R S (S.inv _ ha) hv.1
  have h6 := h.mono fun v hv => (RootOK.of_mul R hd (eD v) hv.2)
  have h7 := h.mono fun v hv => C.arcsin _ (RootOK.of_mul R hd (eD v) hv.2).1.1
    (RootOK.of_mul R hd (eD v) hv.2).1.2
  have hdm : ∀ᶠ v in 𝓝 t, DF (2 * I.fn .arcsin (I.root k 2 * v))
      (b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹))) := (h.and h5).mono fun v hv =>
    hf _ hm _ (by rw [eS v hv.1.2]; exact hv.2.1.1) (by rw [eS v hv.1.2]; exact hv.2.1.2)
  obtain ⟨oA, oD⟩ := h.self_of_nhds
  have dq := ((h7.self_of_nhds.2.comp t ((hasDerivAt_id' t).const_mul (I.root k 2))).const_mul 2)
  have ia := (T.inv _ (RootOK.of_pos R ha)).2
  have ka := (RootOK.of_pos R ha).ne R
  have kd := (RootOK.of_pos R hd).ne R
  have kk := (RootOK.of_pos R hk).ne R
  have nA := oA.ne R
  have n6 := h6.self_of_nhds.1.ne R
  have dF := (C.derivF _ _ hdm.self_of_nhds).comp t dq
  rw [eS t oD] at dF
  refine ⟨⟨⟨⟨⟨(R.pos _ ha).1, (R.pos _ hd).1⟩, .inl d0, (R.pos _ hk).1⟩, .inl ⟨⟨ka, kd⟩, kk⟩⟩,
    ⟨⟨⟨.inl d0, (R.pos _ hk).1⟩, h7.mono fun v hv => hv.1⟩, .inl ⟨a0, e0⟩⟩, hdm⟩,
    (dF.const_mul _).congr_deriv ?_⟩
  rw [h5.self_of_nhds.2, ia, h6.self_of_nhds.2]
  field_simp

/-- RUBI 1.2.2.3 #45 for `e < 0` and `b d > 4 a e`, over ℂ. -/
theorem rule102_nondegenerate_v2fractional_complex : CRule.HoldsFX rule102_nondegenerate.heads
    rule102_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule102_nondegenerate_slit_holdsF
    (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (PosCalc.complex E) (SlitCalc.complex E)
    (ReadsF.complex hE) fun _ h => fullF_complex h⟩

/-- RUBI 1.2.2.3 #49 for `e < 0` and `b d > 4 a e`, in any interpretation with these laws. -/
theorem rule106_nondegenerate_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P)
    (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsE I E DE)
    (hf : ∀ m, m ≠ 1 → FullF I DF m) :
    AntiderivHoldsUnderF I P "x" rule106_nondegenerate.conditions rule106_nondegenerate.body
      rule106_nondegenerate.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule106_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hab, ha, hd, b0, c0, e0, he, hbd⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have a0 := (R.pos _ ha).2
  have d0 := (R.pos _ hd).2
  have h2' := (R.pos 2 T.two_pos).2
  have hk : I.lt 0 (-(e * d⁻¹)) := by
    rw [← neg_mul]; exact S.mul _ _ (R.neg_pos _ he) (S.inv _ hd)
  generalize hk' : -(e * d⁻¹) = k at *
  have hek : e = -(k * d) := by rw [← hk']; field_simp
  subst hek
  have k0 := (R.pos _ hk).2
  have hc : c = -(b * k) := by
    have : d * (c + b * k) = 0 := by linear_combination hab
    linear_combination (mul_eq_zero.1 this).resolve_left d0
  have hbd := (R.pos _ hbd).2
  have hm : b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) ≠ 1 := fun hm => hbd (by
    field_simp at hm; linear_combination -d * hm)
  have hq := R.sq _ (R.pos _ hk).1
  have eD : ∀ v, d + -(k * d) * v ^ 2 = d * (1 - (I.root k 2 * v) ^ 2) := fun v => by
    rw [mul_pow, hq]; ring
  have h4 : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 + c * v ^ 4 ≠ 0 := h1.eventually_nhds.mono fun v hv hA => by
    refine R.radicand_ne (f := fun v => a + b * v ^ 2 + c * v ^ 4) (f' := 2 * v *
      (b + 2 * c * v ^ 2))
      ((((((hasStrictDerivAt_id v).fun_pow 2).const_mul b).const_add a).fun_add
        (((hasStrictDerivAt_id v).fun_pow 4).const_mul c)).congr_deriv (by simp; ring)) ?_ hv hA
    have v0 : v ≠ 0 := by rintro rfl; simp [a0] at hA
    refine mul_ne_zero (mul_ne_zero h2' v0) fun h0 => hbd ?_
    rw [hc] at h0 hA
    have h5 : 2 * k * v ^ 2 = 1 := by
      have : b * (1 - 2 * k * v ^ 2) = 0 := by linear_combination h0
      linear_combination -(mul_eq_zero.1 this).resolve_left b0
    linear_combination 4 * k * d * hA + b * d * (2 * k * v ^ 2 - 1) * h5
  have h : ∀ᶠ v in 𝓝 t, RootOK I (a + b * v ^ 2 + c * v ^ 4) ∧ RootOK I (d + -(k * d) * v ^ 2) := by
    filter_upwards [h1, h2, h3, h4] with v g1 g2 g3 g4
    exact ⟨⟨g1, g4⟩, .of_ne R g2 (K.ne_of_closed_neg_one (by simpa using g3))⟩
  have eS : ∀ v, RootOK I (d + -(k * d) * v ^ 2) →
      1 - b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹)) * I.sin (2 * I.fn .arcsin (I.root k 2 * v)) ^ 2 =
        a⁻¹ * (a + b * v ^ 2 + c * v ^ 4) := fun v hv => by
    obtain ⟨g1, -⟩ := C.arcsin _ (RootOK.of_mul R hd (eD v) hv).1.1 (RootOK.of_mul R hd
        (eD v) hv).1.2
    have hs := C.sin_arcsin _ g1
    have hc2 := C.sq (I.fn .arcsin (I.root k 2 * v))
    rw [hs, mul_pow, hq] at hc2
    have : I.cos (I.fn .arcsin (I.root k 2 * v)) ^ 2 = 1 - k * v ^ 2 := by linear_combination hc2
    rw [T.sin_two, hs, mul_pow, mul_pow, mul_pow, this, hq, hc]
    field_simp; ring
  have h5 := h.mono fun v hv => RootOK.mul R S (S.inv _ ha) hv.1
  have h6 := h.mono fun v hv => (RootOK.of_mul R hd (eD v) hv.2)
  have h7 := h.mono fun v hv => C.arcsin _ (RootOK.of_mul R hd (eD v) hv.2).1.1
    (RootOK.of_mul R hd (eD v) hv.2).1.2
  have hdm : ∀ᶠ v in 𝓝 t, DF (2 * I.fn .arcsin (I.root k 2 * v))
      (b * d * ((-(k * d))⁻¹ * (a⁻¹ * 4⁻¹))) := (h.and h5).mono fun v hv =>
    hf _ hm _ (by rw [eS v hv.1.2]; exact hv.2.1.1) (by rw [eS v hv.1.2]; exact hv.2.1.2)
  obtain ⟨oA, oD⟩ := h.self_of_nhds
  have dq := ((h7.self_of_nhds.2.comp t ((hasDerivAt_id' t).const_mul (I.root k 2))).const_mul 2)
  have ia := (T.inv _ (RootOK.of_pos R ha)).2
  have ka := (RootOK.of_pos R ha).ne R
  have kd := (RootOK.of_pos R hd).ne R
  have kk := (RootOK.of_pos R hk).ne R
  have nA := oA.ne R
  have n6 := h6.self_of_nhds.1.ne R
  have dE := (C.derivE _ _ (C.toE _ _ hdm.self_of_nhds)).comp t dq
  rw [eS t oD] at dE
  refine ⟨⟨⟨(R.pos _ ha).1, ⟨(R.pos _ hd).1, .inl d0, (R.pos _ hk).1⟩, .inl ⟨kd, kk⟩⟩,
    ⟨⟨⟨.inl d0, (R.pos _ hk).1⟩, h7.mono fun v hv => hv.1⟩, .inl ⟨a0, e0⟩⟩,
    hdm.mono fun v hv => C.toE _ _ hv⟩, (dE.const_mul _).congr_deriv ?_⟩
  rw [h5.self_of_nhds.2, ia, h6.self_of_nhds.2]
  field_simp

/-- RUBI 1.2.2.3 #49 for `e < 0` and `b d > 4 a e`, over ℂ. -/
theorem rule106_nondegenerate_v2fractional_complex : CRule.HoldsFX rule106_nondegenerate.heads
    rule106_nondegenerate .complex :=
  ⟨ellipticE_supported_complex, fun E hE => rule106_nondegenerate_slit_holdsF
    (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (PosCalc.complex E) (SlitCalc.complex E)
    (ReadsE.complex hE) fun _ h => fullF_complex h⟩

end slit

end OSR.Rubi.S1_2_2_3
