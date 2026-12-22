module

public import OSR.Rubi.C1.S1_2_2_2.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S1_2_2_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 1.2.2.2 #31, over ℝ. -/
theorem rule37_v2fractional_real :
    CRule.HoldsFX rule37.heads rule37 .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule37, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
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
  have ho : n ≠ 0 := fun h => c0 (by rw [hc, h]; ring)
  have f1 : ∀ v, 2 * a * p + 2 * c * v ^ 2 = 2 * a * p * (1 + n * v ^ 2) := fun v => by
    rw [hc]; ring
  simp only [f1]
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  refine ⟨by ell_dom h', ?_⟩
  have dN : HasDerivAt (fun v => 1 + n * v ^ 2) (2 * n * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul n).const_add 1).congr_deriv (by simp; ring)
  have dP : HasDerivAt (fun v => 1 + p * v ^ 2) (2 * p * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul p).const_add 1).congr_deriv (by simp; ring)
  have pN := hN t pA
  have pP := hP t
  refine ((((((hasDerivAt_id' t).fun_mul (dN.sqrt pN.ne')).fun_mul
      ((dP.sqrt pP.ne').fun_inv (Real.sqrt_pos.2 pP).ne')).mul_const (√a * n)⁻¹).fun_add
    ((arctanE_real (w := fun v => √p * v) (by rw [e5]; exact pN) dq).const_mul
    (-(√a * √p * n)⁻¹))).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    have q3 := Real.sq_sqrt h1.le
    rw [show 2 * a * (1 + n * v ^ 2) * (2 * a * (1 + p * v ^ 2))⁻¹ =
      (1 + n * v ^ 2) / (1 + p * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h1.le, hc]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 ha
    have := Real.sqrt_pos.2 h2
    generalize Heads.realEllipticE _ _ = Y
    nth_rw 1 [← q3]
    nth_rw 1 [← q2]
    generalize √(1 + n * v ^ 2) = X at *
    generalize √(1 + p * v ^ 2) = Z at *
    nth_rw 1 [← hq2]
    generalize √p = q at *
    have hZ : √(Z ^ 2) = Z := Real.sqrt_sq this.le
    rw [hZ]
    field_simp
    rw [hq2]
    linear_combination p * Y * q2
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hN t pA).le]
    have q2 := Real.sq_sqrt pP.le
    have q3 := Real.sq_sqrt pN.le
    have := Real.sqrt_pos.2 pP
    have := Real.sqrt_pos.2 pN
    generalize √(1 + n * t ^ 2) = X at *
    generalize √(1 + p * t ^ 2) = Z at *
    field_simp
    rw [q2, q3]; ring

/-- RUBI 1.2.2.2 #32 for `a > 0`, over ℝ. -/
theorem rule38_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule38_nondegenerate.heads rule38_nondegenerate .real := by
  refine ⟨ellipticE_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (ReadsE.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (ReadsE.real hE).dom
  simp [rule38_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvE, hdE, K.pow_two,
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
  have ho : p ≠ 0 := fun h => c0 (by rw [hc, h]; ring)
  have f1 : ∀ v, 2 * a * n + 2 * c * v ^ 2 = 2 * a * n * (1 + p * v ^ 2) := fun v => by
    rw [hc]; ring
  simp only [f1]
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  refine ⟨by ell_dom h', ?_⟩
  have dN : HasDerivAt (fun v => 1 + p * v ^ 2) (2 * p * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul p).const_add 1).congr_deriv (by simp; ring)
  have dP : HasDerivAt (fun v => 1 + n * v ^ 2) (2 * n * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul n).const_add 1).congr_deriv (by simp; ring)
  have pN := hN t pA
  have pP := hP t
  refine ((((((hasDerivAt_id' t).fun_mul (dN.sqrt pN.ne')).fun_mul
      ((dP.sqrt pP.ne').fun_inv (Real.sqrt_pos.2 pP).ne')).mul_const (√a * p)⁻¹).fun_add
    ((arctanE_real (w := fun v => √n * v) (by rw [e5]; exact pN) dq).const_mul
    (-(√a * √n * p)⁻¹))).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    have q3 := Real.sq_sqrt h1.le
    rw [show 2 * a * (1 + p * v ^ 2) * (2 * a * (1 + n * v ^ 2))⁻¹ =
      (1 + p * v ^ 2) / (1 + n * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h2.le, hc]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 ha
    have := Real.sqrt_pos.2 h2
    generalize Heads.realEllipticE _ _ = Y
    nth_rw 1 [← q3]
    nth_rw 1 [← q2]
    generalize √(1 + p * v ^ 2) = X at *
    generalize √(1 + n * v ^ 2) = Z at *
    nth_rw 1 [← hq2]
    generalize √n = q at *
    have hZ : √(Z ^ 2) = Z := Real.sqrt_sq this.le
    rw [hZ]
    field_simp
    rw [hq2]
    linear_combination n * Y * q2
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hP t).le]
    have q2 := Real.sq_sqrt pP.le
    have q3 := Real.sq_sqrt pN.le
    have := Real.sqrt_pos.2 pP
    have := Real.sqrt_pos.2 pN
    generalize √(1 + p * t ^ 2) = X at *
    generalize √(1 + n * t ^ 2) = Z at *
    field_simp
    rw [q2, q3]; ring

end

end OSR.Rubi.S1_2_2_2
