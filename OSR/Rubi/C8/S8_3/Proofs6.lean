module

public import OSR.Heads.EulerGamma
public import OSR.Heads.HypergeometricPFQ
public import OSR.Rubi.C8.S8_3.Lemmas
public import OSR.Rubi.C8.S8_3.Stated
public import OSR.Toolkit.HypergeometricIntegrals
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: `ExpIntegralEi[b x] / x` over ℝ, for both signs of `b x`

RUBI's formula has no real value for `b x > 0`.  With `Ei(u) = γ + ln |u| + u ₂F₂(1, 1; 2, 2; u)` the
integral is `b x ₃F₃(1, 1, 1; 2, 2, 2; b x) + γ ln |x| + (ln |b x|)² / 2`, for every `x ≠ 0`. -/

namespace OSR.Rubi.S8_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "F" => realHypergeometricPFQ

private theorem ne_neg (m : ℕ) : (1 : ℝ) ≠ -m := by
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  intro h
  linarith

/-- `u ₁F₁(1; 2; u) = e ^ u - 1`. -/
theorem mul_realPFQ_one (u : ℝ) : u * F {1} {2} u = Real.exp u - 1 := by
  have L := realHypergeometricPFQ_laws
  have hd : ∀ z, HasDerivAt (fun z => z * F {1} {2} z - Real.exp z) 0 z := fun z => by
    obtain ⟨d, hd, e⟩ := L.step (a := 0) (b := 0) le_rfl (s := 1) ne_neg z
    rw [show (1 : ℝ) + 1 = 2 by norm_num, L.exp] at e
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hd
    refine (((hasDerivAt_id' z).fun_mul hd).fun_sub (Real.hasDerivAt_exp z)).congr_deriv ?_
    change 1 * F (1 ::ₘ 0) (2 ::ₘ 0) z + z * d - Real.exp z = 0
    linear_combination e
  have h := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) u 0
  simp only [zero_mul, Real.exp_zero, zero_sub] at h
  linear_combination h

theorem realPFQ_one_eq_dslope (u : ℝ) : F {1} {2} u = dslope Real.exp 0 u := by
  rcases eq_or_ne u 0 with rfl | hu
  · have L := realHypergeometricPFQ_laws
    obtain ⟨d, -, e⟩ := L.step (a := 0) (b := 0) le_rfl (s := 1) ne_neg 0
    rw [show (1 : ℝ) + 1 = 2 by norm_num, L.exp, Real.exp_zero, zero_mul, zero_add, one_mul, one_mul] at e
    rw [dslope_same, (Real.hasDerivAt_exp 0).deriv, Real.exp_zero]
    exact e
  · rw [dslope_of_ne _ hu, slope_def_field, sub_zero, Real.exp_zero, ← mul_realPFQ_one, mul_div_cancel_left₀ _ hu]

/-- `∫₀^u (e ^ t - 1) / t dt = u ₂F₂(1, 1; 2, 2; u)`. -/
theorem realSlopeIntegral_exp (u : ℝ) : realSlopeIntegral Real.exp u = u * F {1, 1} {2, 2} u := by
  have L := realHypergeometricPFQ_laws
  have hd : ∀ z, HasDerivAt (fun z => realSlopeIntegral Real.exp z - z * F {1, 1} {2, 2} z) 0 z := fun z => by
    obtain ⟨d, hd, e⟩ := L.step (a := {1}) (b := {2}) (by simp) (s := 1) ne_neg z
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hd e
    refine ((hasDerivAt_realSlopeIntegral Real.differentiable_exp z).fun_sub
      ((hasDerivAt_id' z).fun_mul hd)).congr_deriv ?_
    rw [← realPFQ_one_eq_dslope]
    linear_combination -e
  have h := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) u 0
  simp only [zero_mul, realSlopeIntegral, intervalIntegral.integral_same, sub_zero] at h
  exact sub_eq_zero.1 h

/-- `rule11` for ℝ, for both signs of `b x`: `b x ₃F₃(1, 1, 1; 2, 2, 2; b x) + γ ln |x| + (ln |b x|)² / 2`. -/
def rule11_bothSigns : CRule := {rule11 with
  id := rule11.id ++ "_both_signs"
  shape := .antideriv
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.var "b") (.var "x"))]))) (.app2 .mul (.head ⟨"nums1", "gamma"⟩ (.args [])) (.app1 .ln (.app1 .abs (.var "x"))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app1 .abs (.app2 .mul (.var "b") (.var "x")))) (.int 2))))
  integrals := []
  offCutComplex := []}

noncomputable def rule11_bothSigns.heads : List OSR.HeadSem :=
  [OSR.Heads.expIntegralEi, OSR.Heads.hypergeometricPFQ, OSR.Heads.eulerGamma]

theorem rule11_bothSigns_v2fractional_real :
    CRule.HoldsFX rule11_bothSigns.heads rule11_bothSigns .real := by
  refine ⟨by simp [Supported, rule11_bothSigns.heads, Heads.expIntegralEi, Heads.hypergeometricPFQ,
    Heads.eulerGamma], fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.realWith E
  have ei := expIntegralEiCalc_real (E := E) (hE.single (by simp [rule11_bothSigns.heads]))
  have hc := PFQCalc.real (E := E) (l := rule11_bothSigns.heads) (by simp [rule11_bothSigns.heads]) hE
  have hg := hE Heads.eulerGamma (by simp [rule11_bothSigns.heads]) _ rfl
  simp only [Ext.Gives, Heads.eulerGamma] at hg
  have hγ : (Interp.real.withExt E).ext.head ⟨"nums1", "gamma"⟩ [] = Real.eulerMascheroniConstant := (hg []).1
  have hγ' : (Interp.real.withExt E).ext.headDefined ⟨"nums1", "gamma"⟩ [] := (hg []).2.2 rfl
  simp [rule11_bothSigns, rule11, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, ei.head, ei.dom, hγ, hγ',
    hc.head3, hc.dom3, K.pow_neg_one, K.pow_two, ln_abs_real, absDefined_real, lnDefined_abs_real] at hcs hF ⊢
  generalize env "b" = b at *
  obtain ⟨⟨hb, hx⟩, -⟩ := hF
  refine ⟨⟨⟨fun m h => ?_, hx⟩, hb, hx⟩, ?_⟩
  · have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have ht : t ≠ 0 := hx.self_of_nhds
  have hbt := mul_ne_zero hb ht
  have hd : ∀ z : ℝ, z ≠ 0 → HasDerivAt Real.log z⁻¹ z := fun z hz => Real.hasDerivAt_log hz
  have H := realHypergeometricPFQ_laws.gamma_over_x (-b) Real.eulerMascheroniConstant ht (neg_ne_zero.2 hb)
    (hd t ht) (hd (-b * t) (mul_ne_zero (neg_ne_zero.2 hb) ht))
  simp only [neg_mul, neg_neg, Real.log_neg_eq_log] at H
  refine (H.fun_neg.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [Heads.realExpIntegralEi, realSlopeIntegral_exp]
    ring
  · change b * v * F {1, 1, 1} {2, 2, 2} (b * v) + _ + _ = _
    ring

end

end OSR.Rubi.S8_3
