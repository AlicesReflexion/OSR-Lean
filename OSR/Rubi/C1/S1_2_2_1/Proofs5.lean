module

public import OSR.Rubi.C1.S1_2_2_1.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_2_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.2.2.1 #12, over ℝ. -/
theorem rule37_v2fractional_real :
    CRule.HoldsFX rule37.heads rule37 .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule37, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, b0, c0, -, hs0⟩ := hcs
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
  have hs : 0 < p := by
    have : (b + r) * a⁻¹ = 2 * p := by rw [hp]; field_simp
    rw [this] at hs0; linarith
  have ha : 0 < a := by
    by_contra h0
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 h0) a0
    have h1 : 0 < n := by nlinarith
    have h2 : 0 < (1 + n * t ^ 2) * (1 + p * t ^ 2) := by positivity
    have := eA t; nlinarith
  have hN : ∀ v, 0 < A v → 0 < 1 + n * v ^ 2 := fun v hv => by
    rw [eA] at hv
    have h1 : 0 < 1 + p * v ^ 2 := by positivity
    have := pos_of_mul_pos_right hv ha.le
    first
      | exact pos_of_mul_pos_left this h1.le
      | exact pos_of_mul_pos_right this h1.le
  have e1 : (2 * a * p) * (a⁻¹ * 2⁻¹) = p := by field_simp
  have e2 : 2 * r * (2 * a * p)⁻¹ = 1 - n * p⁻¹ := by
    rw [hrn]; field_simp
  have e3 : ∀ v, 2 * a + 2 * a * n * v ^ 2 = 2 * a * (1 + n * v ^ 2) := fun v => by ring
  have e4 : ∀ v, 2 * a + 2 * a * p * v ^ 2 = 2 * a * (1 + p * v ^ 2) := fun v => by ring
  simp only [hp, hn, e1, e2, e3, e4] at *
  have hq2 := Real.sq_sqrt hs.le
  have hq := Real.sqrt_pos.2 hs
  have e5 : ∀ v, 1 + (1 - (1 - n * p⁻¹)) * (√p * v) ^ 2 = 1 + n * v ^ 2 := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have e6 : ∀ v, 1 + (√p * v) ^ 2 = 1 + p * v ^ 2 := fun v => by rw [mul_pow, hq2]
  have hP : ∀ v, 0 < 1 + p * v ^ 2 := fun v => by positivity
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < 1 + n * v ^ 2 := h.mono fun v hv => ⟨hv, hN v hv⟩
  have dq : HasDerivAt (fun v => √p * v) √p t := by simpa using (hasDerivAt_id t).const_mul √p
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (√p * v)) (1 - n * p⁻¹) :=
    h.mono fun v hv => arctan_dom_real (by rw [e5]; exact hN v hv)
  refine ⟨by ell_dom h', ?_⟩
  refine (((arctanF_real (w := fun v => √p * v) (by rw [e5]; exact hN t pA) dq).const_mul
    ((√a)⁻¹ * (√p)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    rw [show 2 * a * (1 + n * v ^ 2) * (2 * a * (1 + p * v ^ 2))⁻¹ =
      (1 + n * v ^ 2) / (1 + p * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h1.le]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize Heads.realEllipticF _ _ = Y
    generalize √(1 + n * v ^ 2) = X at *
    generalize √a = s at *
    field_simp
    rw [q2]
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hN t pA).le]
    have := Real.sqrt_pos.2 (hP t)
    have := Real.sqrt_pos.2 (hN t pA)
    field_simp

/-- RUBI 1.2.2.1 #13 for `a > 0`, over ℝ. -/
theorem rule38_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule38_nondegenerate.heads rule38_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule38_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, b0, c0, ⟨-, hs0⟩, ha⟩ := hcs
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
  have hs : 0 < n := by
    have : (b + -r) * a⁻¹ = 2 * n := by rw [hn]; field_simp
    rw [this] at hs0; linarith
  have hN : ∀ v, 0 < A v → 0 < 1 + p * v ^ 2 := fun v hv => by
    rw [eA] at hv
    have h1 : 0 < 1 + n * v ^ 2 := by positivity
    have := pos_of_mul_pos_right hv ha.le
    first
      | exact pos_of_mul_pos_left this h1.le
      | exact pos_of_mul_pos_right this h1.le
  have e1 : (2 * a * n) * (a⁻¹ * 2⁻¹) = n := by field_simp
  have e2 : -(2 * r * (2 * a * n)⁻¹) = 1 - p * n⁻¹ := by
    rw [hrn]; field_simp; ring
  have e3 : ∀ v, 2 * a + 2 * a * p * v ^ 2 = 2 * a * (1 + p * v ^ 2) := fun v => by ring
  have e4 : ∀ v, 2 * a + 2 * a * n * v ^ 2 = 2 * a * (1 + n * v ^ 2) := fun v => by ring
  simp only [hp, hn, e1, e2, e3, e4] at *
  have hq2 := Real.sq_sqrt hs.le
  have hq := Real.sqrt_pos.2 hs
  have e5 : ∀ v, 1 + (1 - (1 - p * n⁻¹)) * (√n * v) ^ 2 = 1 + p * v ^ 2 := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have e6 : ∀ v, 1 + (√n * v) ^ 2 = 1 + n * v ^ 2 := fun v => by rw [mul_pow, hq2]
  have hP : ∀ v, 0 < 1 + n * v ^ 2 := fun v => by positivity
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < 1 + p * v ^ 2 := h.mono fun v hv => ⟨hv, hN v hv⟩
  have dq : HasDerivAt (fun v => √n * v) √n t := by simpa using (hasDerivAt_id t).const_mul √n
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (√n * v)) (1 - p * n⁻¹) :=
    h.mono fun v hv => arctan_dom_real (by rw [e5]; exact hN v hv)
  refine ⟨by ell_dom h', ?_⟩
  refine (((arctanF_real (w := fun v => √n * v) (by rw [e5]; exact hN t pA) dq).const_mul
    ((√a)⁻¹ * (√n)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    rw [show 2 * a * (1 + p * v ^ 2) * (2 * a * (1 + n * v ^ 2))⁻¹ =
      (1 + p * v ^ 2) / (1 + n * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h2.le]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize Heads.realEllipticF _ _ = Y
    generalize √(1 + p * v ^ 2) = X at *
    generalize √a = s at *
    field_simp
    rw [q2]
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hP t).le]
    have := Real.sqrt_pos.2 (hP t)
    have := Real.sqrt_pos.2 (hN t pA)
    field_simp

/-- RUBI 1.2.2.1 #16 for `b² < 4 a c` or `b/a > 0`, over ℝ. -/
theorem rule41_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule41_nondegenerate.heads rule41_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule41_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, ⟨-, hba⟩, a0, b0, c0, hdb⟩ := hcs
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
  obtain ⟨hm, e⟩ := quartic_param (b := b) hq4 hq ha (by
    rcases hdb with h | ⟨-, h⟩
    · left; linarith
    · right
      have := mul_pos h ha
      rwa [inv_mul_cancel_right₀ a0] at this)
  replace e : ∀ v, A v = _ := fun v => (hA v).symm.trans (e v)
  have hs := h.mono fun v hv => (two_arctan_factor (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arctan (q * v))
      (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one hm _
  refine ⟨by ell_dom h, ?_⟩
  refine (((two_arctan_F ha pA hm (e t)).const_mul (2 * q * √a)⁻¹).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(two_arctan_factor ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · field_simp

/-- RUBI 1.2.2.1 #15 for `a > 0` and `c < 0`, over ℝ. -/
theorem rule40_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule40_nondegenerate.heads rule40_nondegenerate .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule40_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, b0, c0, ⟨-, hs0⟩, ha, hc0⟩ := hcs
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
  have dF := ampF (g := fun v => Real.arcsin (√n' * v)) hdm.self_of_nhds
    (hasDerivAt_arcsin_of_sq (w := fun v => √n' * v) dq rfl (by rw [e5]; exact hN t pA))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds, e6])
  have hr' : r ^ 2 = b ^ 2 + -(4 * a * c) := hr2
  have hn0 : 2 * a * -n' ≠ 0 := by simp [a0, hs.ne']
  refine ⟨by ell_dom h', ?_⟩
  refine ((dF.const_mul ((√a)⁻¹ * (√n')⁻¹)).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    rw [eA, Real.sqrt_mul ha.le, Real.sqrt_mul h1.le]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize √(1 + -n' * v ^ 2) = X at *
    field_simp
  · rw [e5, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hN t pA).le]
    have := Real.sqrt_pos.2 (hP t)
    have := Real.sqrt_pos.2 (hN t pA)
    field_simp

/-- Rubi 4.17.3.0 1.2.2.1 #16, over ℝ. -/
theorem rule16_v2fractional_real :
    CRule.HoldsFX rule16.heads rule16 .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule16, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * c * t ^ 3) t := by
    rw [show A = fun v => a + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hc, ⟨-, hed⟩, d0, e0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ d + e * v ^ 2 ≠ 0 := h2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by rw [hk] at hed; linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  have hck : c = -a * k ^ 2 := by
    have : d ^ 2 * (c + a * k ^ 2) = 0 := by rw [he] at hab; linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have eA : ∀ v, A v = -a * ((k * v ^ 2 - 1) * (1 + k * v ^ 2)) := fun v => by
    rw [← hA, hck]; ring
  have na : 0 < -a := neg_pos.2 ha
  have hD : ∀ v, 0 < A v → 0 < k * v ^ 2 - 1 := fun v hv => by
    rw [eA] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv na.le) (by positivity)
  have f1 : ∀ v, -(-k * v ^ 2) = k * v ^ 2 := fun v => by ring
  have f2 : ∀ v, -1 + k * v ^ 2 = k * v ^ 2 - 1 := fun v => by ring
  have f3 : -(2 * a) = 2 * -a := by ring
  simp only [hk, f1, f2, f3] at *
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < k * v ^ 2 - 1 ∧ 0 < k * v ^ 2 :=
    h.mono fun v hv => ⟨hv.1, hD v hv.1, by linarith [hD v hv.1]⟩
  have hw : ∀ᶠ v in 𝓝 t, √(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹ =
      √2 * √1 * (√(1 + k * v ^ 2))⁻¹ := h'.mono fun v hv => by
    rw [eA, Real.sqrt_mul zero_le_two, Real.sqrt_mul na.le, Real.sqrt_mul hv.2.1.le, Real.sqrt_one]
    have := Real.sqrt_pos.2 na
    have := Real.sqrt_pos.2 hv.2.1
    field_simp
  have key := fun v (hv : 1 < k * v ^ 2) => arcsinHalf (t := v) one_pos hk0 hv
  have hl1 : ∀ᶠ v in 𝓝 t, -1 ≤ √(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹ := by
    filter_upwards [hw, h'] with v h1 h2
    rw [h1]; exact (key v (by linarith [h2.2.1])).1.2
  have hl2 : ∀ᶠ v in 𝓝 t, √(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹ ≤ 1 := by
    filter_upwards [hw, h'] with v h1 h2
    rw [h1]; exact (key v (by linarith [h2.2.1])).1.1
  have hdF : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain
      (Real.arcsin (√(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹)) 2⁻¹ :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one (by norm_num) _
  have hdE : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain
      (Real.arcsin (√(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹)) 2⁻¹ := hdF.mono fun v h => .inr h
  obtain ⟨pA, pD, pk⟩ := h'.self_of_nhds
  obtain ⟨-, -, dF, dE⟩ := key t (by linarith)
  have t0 : t ≠ 0 := fun h => by rw [h] at pk; simp at pk
  have pde := h.self_of_nhds.2
  have dX := (dA.sqrt pA.ne').fun_inv (Real.sqrt_pos.2 pA).ne'
  have pa : 0 ≤ 2 * -a := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((((hasDerivAt_id' t).fun_mul (dX.mul_const d⁻¹)).fun_add
    (dE.const_mul (-(t * (√(k * t ^ 2))⁻¹ * (√(2 * -a))⁻¹ * d⁻¹)))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hw, sign_eventually hk0 t0] with v h1 h2
    rw [h1, ← h2]; ring
  · have pC : 0 < 1 + k * t ^ 2 := by positivity
    rw [eA, Real.sqrt_mul zero_le_two, Real.sqrt_mul na.le, Real.sqrt_mul pD.le, Real.sqrt_one,
      show d + e * t ^ 2 = -d * (k * t ^ 2 - 1) by rw [he]; ring, hck]
    have q1 := Real.sq_sqrt pC.le
    have q2 := Real.sq_sqrt pD.le
    have q3 := Real.sq_sqrt na.le
    have q4 := Real.sq_sqrt pk.le
    have r1 := Real.sqrt_pos.2 pC
    have r2 := Real.sqrt_pos.2 pD
    have r3 := Real.sqrt_pos.2 na
    have r4 := Real.sqrt_pos.2 pk
    have r5 := Real.sqrt_pos.2 (zero_lt_two (α := ℝ))
    generalize √(1 + k * t ^ 2) = C at *
    generalize √(k * t ^ 2 - 1) = D at *
    generalize √(k * t ^ 2) = G at *
    generalize √(-a) = u at *
    generalize √2 = w at *
    rw [← q1, ← q2, ← q3]
    field_simp
    rw [q1, q2]; ring

/-- Rubi 4.17.3.0 1.2.2.1 #18, over ℝ. -/
theorem rule18_v2fractional_real :
    CRule.HoldsFX rule18.heads rule18 .real := by
  refine ⟨by simp [Supported, Heads.ellipticE, Heads.ellipticF, rule18.heads], fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real (fun h hh => hE h (by simp at hh; subst hh; simp [rule18.heads]))).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real (fun h hh => hE h (by simp at hh; subst hh; simp [rule18.heads]))).dom
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real (fun h hh => hE h (by simp at hh; subst hh; simp [rule18.heads]))).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real (fun h hh => hE h (by simp at hh; subst hh; simp [rule18.heads]))).dom
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (4 * c * t ^ 3) t := by
    rw [show A = fun v => a + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _ |>.congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hab, ha, hc, ⟨-, hed⟩, d0, e0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v ∧ d + e * v ^ 2 ≠ 0 := h2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), left_ne_zero_of_mul this⟩
  obtain ⟨k, hk⟩ : ∃ k, e * d⁻¹ = -k := ⟨-(e * d⁻¹), (neg_neg _).symm⟩
  have hk0 : 0 < k := by rw [hk] at hed; linarith
  have he : e = -k * d := by rw [← hk]; field_simp
  have hck : c = -a * k ^ 2 := by
    have : d ^ 2 * (c + a * k ^ 2) = 0 := by rw [he] at hab; linear_combination hab
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  have eA : ∀ v, A v = -a * ((k * v ^ 2 - 1) * (1 + k * v ^ 2)) := fun v => by
    rw [← hA, hck]; ring
  have na : 0 < -a := neg_pos.2 ha
  have hD : ∀ v, 0 < A v → 0 < k * v ^ 2 - 1 := fun v hv => by
    rw [eA] at hv
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hv na.le) (by positivity)
  have f1 : ∀ v, -(-k * v ^ 2) = k * v ^ 2 := fun v => by ring
  have f2 : ∀ v, -1 + k * v ^ 2 = k * v ^ 2 - 1 := fun v => by ring
  have f3 : -(2 * a) = 2 * -a := by ring
  simp only [hk, f1, f2, f3] at *
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < k * v ^ 2 - 1 ∧ 0 < k * v ^ 2 :=
    h.mono fun v hv => ⟨hv.1, hD v hv.1, by linarith [hD v hv.1]⟩
  have hw : ∀ᶠ v in 𝓝 t, √(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹ =
      √2 * √1 * (√(1 + k * v ^ 2))⁻¹ := h'.mono fun v hv => by
    rw [eA, Real.sqrt_mul zero_le_two, Real.sqrt_mul na.le, Real.sqrt_mul hv.2.1.le, Real.sqrt_one]
    have := Real.sqrt_pos.2 na
    have := Real.sqrt_pos.2 hv.2.1
    field_simp
  have key := fun v (hv : 1 < k * v ^ 2) => arcsinHalf (t := v) one_pos hk0 hv
  have hl1 : ∀ᶠ v in 𝓝 t, -1 ≤ √(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹ := by
    filter_upwards [hw, h'] with v h1 h2
    rw [h1]; exact (key v (by linarith [h2.2.1])).1.2
  have hl2 : ∀ᶠ v in 𝓝 t, √(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹ ≤ 1 := by
    filter_upwards [hw, h'] with v h1 h2
    rw [h1]; exact (key v (by linarith [h2.2.1])).1.1
  have hdF : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain
      (Real.arcsin (√(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹)) 2⁻¹ :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one (by norm_num) _
  have hdE : ∀ᶠ v in 𝓝 t, Heads.RealEllipticEDomain
      (Real.arcsin (√(2 * -a) * √(k * v ^ 2 - 1) * (√(A v))⁻¹)) 2⁻¹ := hdF.mono fun v h => .inr h
  obtain ⟨pA, pD, pk⟩ := h'.self_of_nhds
  obtain ⟨-, -, dF, dE⟩ := key t (by linarith)
  have t0 : t ≠ 0 := fun h => by rw [h] at pk; simp at pk
  have pde := h.self_of_nhds.2
  have dX := (dA.sqrt pA.ne').fun_inv (Real.sqrt_pos.2 pA).ne'
  have pa : 0 ≤ 2 * -a := by linarith
  have h4 := h.mono fun v hv => hv.2
  refine ⟨by ell_dom h', ?_⟩
  refine ((((hasDerivAt_id' t).fun_mul (dX.mul_const (-e⁻¹))).fun_add
    ((dE.fun_sub dF).const_mul (t * (√(k * t ^ 2))⁻¹ * (√(2 * -a))⁻¹ * e⁻¹))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hw, sign_eventually hk0 t0] with v h1 h2
    rw [h1, ← h2]; ring
  · have pC : 0 < 1 + k * t ^ 2 := by positivity
    rw [eA, Real.sqrt_mul zero_le_two, Real.sqrt_mul na.le, Real.sqrt_mul pD.le, Real.sqrt_one,
      show d + e * t ^ 2 = -d * (k * t ^ 2 - 1) by rw [he]; ring, hck]
    have q1 := Real.sq_sqrt pC.le
    have q2 := Real.sq_sqrt pD.le
    have q3 := Real.sq_sqrt na.le
    have q4 := Real.sq_sqrt pk.le
    have r1 := Real.sqrt_pos.2 pC
    have r2 := Real.sqrt_pos.2 pD
    have r3 := Real.sqrt_pos.2 na
    have r4 := Real.sqrt_pos.2 pk
    have r5 := Real.sqrt_pos.2 (zero_lt_two (α := ℝ))
    generalize √(1 + k * t ^ 2) = C at *
    generalize √(k * t ^ 2 - 1) = D at *
    generalize √(k * t ^ 2) = G at *
    generalize √(-a) = u at *
    generalize √2 = w at *
    rw [← q1, ← q2, ← q3]
    field_simp
    rw [q1, q2, q4, he]; ring

end

section slit

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- RUBI 1.2.2.1 #15 for `a > 0` and `c < 0`, in any interpretation with these laws. -/
theorem rule40_nondegenerate_slit_holdsF [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerCalc I P)
    (R : EllipticRoot I P)
    (C : EllipticCalc I F E DF DE) (S : PosCalc I) (T : SlitCalc I) (rd : ReadsF I F DF) :
    AntiderivHoldsUnderF I P "x" rule40_nondegenerate.conditions rule40_nondegenerate.body
      rule40_nondegenerate.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rule40_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, a0, b0, c0, ⟨-, hs⟩, ha, hc⟩ := hcs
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
  obtain ⟨g1, g2, g3⟩ := C.arcsinF (w := fun v => I.root n 2 * v) (t := t)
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
  refine ⟨⟨⟨⟨⟨⟨hD, .inl a0⟩, h1'⟩, ⟨hD, .inl a0⟩, h2'⟩, ⟨⟨⟨hD, .inl a0⟩, hn1⟩, h1⟩,
    h3.mono fun v hv => .inl ⟨k1, hv⟩⟩, ⟨⟨⟨⟨hD, .inl a0⟩, hn1⟩, g1⟩, hD, .inl (neg_ne_zero.2 e8)⟩,
      g2⟩,
    ((g3.const_mul ((I.root a 2)⁻¹ * (I.root n 2)⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_⟩
  · have := hv.1.ne R
    have := hv.2.1.ne R
    dsimp only
    rw [hv.2.2]
    generalize I.root (1 - n * v ^ 2) 2 = X at *
    generalize I.root (1 + p * v ^ 2) 2 = Y at *
    field_simp
  · rw [o3]; field_simp

/-- RUBI 1.2.2.1 #15 for `a > 0` and `c < 0`, over ℂ. -/
theorem rule40_nondegenerate_v2fractional_complex : CRule.HoldsFX rule40_nondegenerate.heads
    rule40_nondegenerate .complex :=
  ⟨ellipticF_supported_complex, fun E hE => rule40_nondegenerate_slit_holdsF
    (PowerCalc.complexWith E)
    (EllipticRoot.complex E) (EllipticCalc.complex E) (PosCalc.complex E) (SlitCalc.complex E)
    (ReadsF.complex hE)⟩

end slit

end OSR.Rubi.S1_2_2_1
