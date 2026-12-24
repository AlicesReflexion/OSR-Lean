module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Heads.Polynomial
public import OSR.Rubi.C3.S3_4.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.ReadsDerivative

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_4

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule22_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule22.x rule22.conditions rule22.body rule22.result
      rule22.integrals rule22.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"h", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.root_scaled K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.denominator], fun E hE => rule22_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule22.heads]) _ rfl)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.denominator], fun E hE => rule22_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule22.heads]) _ rfl)⟩

theorem rule34_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (L : PowerRoot P) (D : ReadsDenominator I) :
    AntiderivSubstHoldsF I P rule34.x rule34.conditions rule34.body rule34.result
      rule34.integrals rule34.substs :=
  antiderivSubstHoldsF_root K A D (.inr (.inl ⟨"h", by decide, by decide, fun _ hc => ne_zero_of_ne
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.root_param K r (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _
    (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.root_param K r
    (ne_zero_of_ne (hc _ (List.mem_of_getElem? (i := 4) rfl))) (hc _ (List.mem_of_getElem? (i := 2)
    rfl)))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads, Heads.denominator], fun E hE => rule34_substF (PowerCalc.realWith E)
    (Toolkit.PowerAlg.realWith E) (PowerRoot.realWith E)
    (hE Heads.denominator (by simp [rule34.heads]) _ rfl)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads, Heads.denominator], fun E hE => rule34_substF (PowerCalc.complexWith E)
    (Toolkit.PowerAlg.complexWith E) (PowerRoot.complexWith E)
    (hE Heads.denominator (by simp [rule34.heads]) _ rfl)⟩

end

/-! `Li₂(1 - u)` for a rational function `u`. -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.4 #30, in any interpretation with these laws. -/
theorem rule1_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hD : ReadsDerivative I) (ha : ReadsAgree I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPoly f)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis) (hl0 : DifferentiableAt 𝕜 (Lis 2) 0) :
    AntiderivHoldsUnderF I P "x" rule1.conditions rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, pl.head, pl.dom,
    K.pow_neg_one, hD.val, hD.dom, ha _ _, hpoly, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere] at hcs hF ⊢
  generalize env "m" = m at *
  obtain ⟨⟨n, hn⟩, -, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, ⟨⟨-, hk, -⟩, hag⟩, m0⟩ := hcs
  obtain ⟨⟨hP, hPm⟩, ⟨hp1, hq1, hq2⟩, hL⟩ := hF
  have hq3 := hq2.mono fun v hv => K.ne_of_closed_neg_one hv
  obtain rfl : m = n := (I.toInt?_eq _ _).1 hn
  have hag := hag t
  simp only [hn] at hag
  have hu : DifferentiableAt 𝕜 (fun v => I.ext.fn "p" [v] * (I.ext.fn "q" [v])⁻¹) t := by
    have hp' : ∀ v, I.ext.fn "p" [v] = pp.eval v := fun v => (hp v).2
    have hq' : ∀ v, I.ext.fn "q" [v] = pq.eval v := fun v => (hq v).2
    simp only [hp', hq'] at hq3 ⊢
    exact (Polynomial.differentiableAt pp).fun_mul ((Polynomial.differentiableAt pq).fun_inv
      hq3.self_of_nhds)
  have hag := hag hP.self_of_nhds n rfl (fun _ => K.ne_zero _ _ hPm.self_of_nhds)
    hp1.self_of_nhds hq1.self_of_nhds hq3.self_of_nhds hk t hp1.self_of_nhds hq1.self_of_nhds
    hq3.self_of_nhds hp1 hq1 hq3 hu
  have hL' : ∀ᶠ x in 𝓝 t, 1 + -(I.ext.fn "p" [x] * (I.ext.fn "q" [x])⁻¹) ∈ DLis :=
    hL.mono fun x h => by rw [← sub_eq_add_neg]; exact (hln _ h).2
  refine ⟨⟨hk, ⟨hp1, hq1, hq2⟩, hL'⟩, ?_⟩
  rw [K.pow_int]
  generalize hu' : (fun v => I.ext.fn "p" [v] * (I.ext.fn "q" [v])⁻¹) = u at *
  have eu : ∀ v, I.ext.fn "p" [v] * (I.ext.fn "q" [v])⁻¹ = u v := fun v => congrFun hu' v
  simp only [eu] at *
  have hw := hu.hasDerivAt.fun_neg.const_add 1
  by_cases h0 : 1 + -u t = 0
  · -- `u = 1`: the integrand and `k u'` are `0`
    rw [h0, mul_zero] at hag
    have h1 : I.ln (u t) = 0 := by
      have := pl.one _ hL'.self_of_nhds
      rw [h0, pl.zero, sub_zero] at this
      rw [show u t = 1 by linear_combination -h0]
      exact neg_eq_zero.1 this.symm
    have H := HasDerivAt.comp (h₂ := Lis 2) t (by rw [h0]; exact hl0.hasDerivAt) hw
    refine (H.const_mul _).congr_deriv ?_
    rw [h1, mul_zero]
    linear_combination deriv (Lis 2) 0 * hag
  · have H := pl.comp (s := 1) (w := fun x => 1 + -u x) (ρ := -deriv u t * (1 + -u t)⁻¹)
      hL'.self_of_nhds h0 (hw.congr_deriv (by field_simp))
    rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -u t) = u t by ring] at H
    refine (H.const_mul _).congr_deriv ?_
    have hi := mul_inv_cancel₀ h0
    linear_combination (-(I.ln (u t) * (1 + -u t)⁻¹)) * hag +
      I.ext.fn "Pq" [t] ^ n * I.ln (u t) * hi

/-- RUBI 3.4 #30, over ℝ. -/
theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyLog, Heads.derivative, Heads.polyQ, Heads.agree],
    fun E hE => rule1_holdsF (PowerCalc.realWith E)
      (PolyLogCalc.real (Ext.Admits.single hE (by simp [rule1.heads])))
      (readsDerivative_real (by simp [rule1.heads]) hE) (readsAgree_real (by simp [rule1.heads]) hE)
      (fun f => hE Heads.polyQ (by simp [rule1.heads]) _ rfl [f] [])
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 by linarith [show 0 < z from hz]⟩)
      (by
        have h := (Heads.differentiableAt_complexPolyLog (2 : ℝ)
          (Heads.ofReal_mem_polyLogPlane.2 zero_lt_one)).hasDerivAt.real_of_complex
        exact h.differentiableAt)⟩

end

end OSR.Rubi.S3_4
