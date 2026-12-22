module

public import OSR.Rubi.C4.S4_1_2_1.Stated3
public import OSR.Toolkit.EllipticReal
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi.S4_1_2_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.1.2.1 #80, over ℝ. -/
theorem rule83_v2fractional_real :
    CRule.HoldsFX rule83.heads rule83 .real := by
  refine ⟨ellipticF_supported_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (ReadsF.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (ReadsF.real hE).dom
  simp [rule83, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hvF, hdF, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.real, intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hab, hd, hbd, a0, b0, f0, d0⟩ := hcs
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have eb : ∀ u, a + b * Real.sin u = a + b * d * (d * Real.sin u) := fun u => by
    linear_combination (-b * Real.sin u) * hd2
  simp only [eb] at *
  have hab0 : 0 < a + b * d := by
    have : a ^ 2 < (b * d) ^ 2 := by rw [mul_pow, hd2, mul_one]; exact hab
    linarith [(abs_lt.1 ((sq_lt_sq.1 this).trans_eq (abs_of_pos hbd))).1]
  have h : ∀ᶠ v in 𝓝 t, 0 < d * Real.sin (e + f * v) ∧
      0 < a + b * d * (d * Real.sin (e + f * v)) := hF.2.mono fun v hv => by
    have := ne_of_neg_one_real hv fun h => mul_ne_zero h.1 h.2
    exact ⟨pos_of_sqrt_ne (right_ne_zero_of_mul this), pos_of_sqrt_ne (left_ne_zero_of_mul this)⟩
  have hl1 := h.mono fun v hv => (arcsinCos_bound hd hv.1).1
  have hl2 := h.mono fun v hv => (arcsinCos_bound hd hv.1).2
  have hdF := h.mono fun v hv => arcsinCos_dom hd hv.1 hab0 hv.2
  have hdE := hdF.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have h' := h.mono fun v hv => (⟨hv, by linarith [hv.1]⟩ : _ ∧ 0 < 1 + d * Real.sin (e + f * v))
  obtain ⟨pS, pA⟩ := h.self_of_nhds
  have dg := hasDerivAt_arcsinCos hd pS
  have hS := arcsinCos_param hd pS hab0
  have p1 : 0 < 1 + d * Real.sin (e + f * t) := by linarith
  refine ⟨by ell_dom h', ?_⟩
  refine ((ampF (g := fun v => Real.arcsin (Real.cos (e + f * v) * (1 + d * Real.sin (e + f * v))⁻¹))
    hdF.self_of_nhds dg hS).const_mul
    (-(2 * d * ((√(a + b * d))⁻¹ * f⁻¹)))).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => by dsimp only; ring)
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul hab0.le]
  have q1 := Real.sq_sqrt p1.le
  have r1 := Real.sqrt_pos.2 p1
  have r2 := Real.sqrt_pos.2 pS
  have r3 := Real.sqrt_pos.2 pA
  have r4 := Real.sqrt_pos.2 hab0
  generalize √(a + b * d * (d * Real.sin (e + f * t))) = Y at *
  generalize √(a + b * d) = Z at *
  field_simp
  rw [hd2, Real.sq_sqrt zero_le_two, mul_one]

end

end OSR.Rubi.S4_1_2_1
