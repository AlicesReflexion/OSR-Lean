module

public import OSR.Toolkit.EllipticPiFactor
public import OSR.Rubi.C4.S4_5_1_1.Stated3
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # RUBI 4.5.1.1 #14 and #18 over ℂ: EllipticPi -/

namespace OSR.Rubi.S4_5_1_1
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule15_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule15.conditions rule15.body rule15.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule15, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = e', hd : env "d" = f at *
  obtain ⟨h1, a0, b0, f0, -⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hs := hF.1
  have hk := cosecant_varies f0 hs
  have hA : ∀ᶠ v in 𝓝 t, a + b * FnC.csc (e' + f * v) ≠ 0 := by
    filter_upwards [hF.2.eventually_nhds, hs.eventually_nhds] with s h1 h3
    exact Complex.slitPlane_ne_zero ((((cosecant_varies f0 h3).const_mul b0).const_add a).slit
      (h3.mono fun v hv => ((cosecant_deriv hv).differentiableAt.const_mul b).const_add a) h1)
  simp only [rule15, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨(hA.and hs).mono fun v hv => by
      simp [DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex, hv.1, hv.2, ha, hb, hc, hd], .inl ?_⟩
  · refine ((hk.ratio (α := 1) (β := -1) (γ := a) (δ := b) (fun h => hab (by linear_combination -h)) hA).const_mul (neg_ne_zero.2 b0)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd]; ring
  · refine ((hk.ratio (α := 1) (β := 1) (γ := a) (δ := b) (fun h => hab' (by linear_combination h)) hA).const_mul b0).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd]; ring
  · refine ((hk.ratio (α := 0) (β := 1) (γ := a) (δ := b) (fun h => a0 (by linear_combination h)) hA).const_mul b0).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd]; ring

/-- RUBI 4.5.1.1 #14, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule15]) ellipticPi_supported_complex
    (fun E _ => rule15_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule15, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = e, env "d" = f at *
  obtain ⟨h1, a0, b0, f0, h3, h4⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hr := slit_of_sqrt_ne h3 h4
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * FnC.csc (e + f * v) ∈ Complex.slitPlane ∧
      Complex.cos (e + f * v) ≠ 0 ∧ Complex.sin (e + f * v) ≠ 0 := by
    filter_upwards [hF.1, hF.2, hC.1, hC.2.1] with v l1 l2 l3 l4
    refine ⟨l2.resolve_right fun h0 => Complex.slitPlane_ne_zero l3 (by simp [h0]), fun h0 => ?_, l1⟩
    have h2 := cosecant_sq_of_cos h0
    refine mul_ne_zero (Complex.slitPlane_ne_zero l3) (Complex.slitPlane_ne_zero l4) ?_
    linear_combination (b ^ 2 * (a + b * FnC.csc (e + f * v))⁻¹ ^ 2) * h2
  have S0 := S.self_of_nhds
  have hk := cosecant_deriv S0.2.2
  have hAd := (hk.const_mul b).const_add a
  have A0 := Complex.slitPlane_ne_zero S0.1
  have qA := complexSqrt_ne_zero S0.1
  have hg : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 S0.2.1) (by fun_prop)
  have hg0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero S0.2.2 S0.2.1
  have hW' : HasDerivAt (fun v => (a + b) * (a + b * FnC.csc (e + f * v))⁻¹) _ t :=
    (hAd.fun_inv A0).const_mul (a + b)
  have hW : ∀ v, (FnC.sqrt (a + b) * (FnC.sqrt (a + b * FnC.csc (e + f * v)))⁻¹) ^ 2 =
      (a + b) * (a + b * FnC.csc (e + f * v))⁻¹ := fun v => by rw [mul_pow, inv_pow, sq, sq]
  obtain ⟨p1, p2⟩ := rootsPi_complex (n := a * (a + b)⁻¹) (m := (a + -b) * (a + b)⁻¹)
    (P := fun v => 2 * ((FnC.sqrt (a + b))⁻¹ * f⁻¹) * (a + b * FnC.csc (e + f * v)) *
      Complex.tan (e + f * v))
    (M₁ := fun v => -(b * (1 + -FnC.csc (e + f * v)) * (a + b * FnC.csc (e + f * v))⁻¹))
    (M₂ := fun v => b * (1 + FnC.csc (e + f * v)) * (a + b * FnC.csc (e + f * v))⁻¹)
    (C := 4 * b ^ 2 * ((a + b)⁻¹ * f⁻¹ ^ 2))
    ((hAd.differentiableAt.const_mul _).fun_mul hg)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero h4)
      (inv_ne_zero f0))) A0) hg0)
    ((complexSqrt_differentiable (u := fun v => a + b * FnC.csc (e + f * v)) S0.1
      hAd.differentiableAt).fun_inv qA |>.const_mul (FnC.sqrt (a + b))) hW hW'
    (mul_ne_zero h4 (inv_ne_zero qA)) (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      have hv := Complex.slitPlane_ne_zero l1.1
      refine ⟨l2, l3, ?_, by field_simp; ring, by field_simp; ring, ?_⟩
      · convert l4 using 1
        field_simp; ring
      · have h2 := tan_cosecant l1.2.1 l1.2.2
        simp only [mul_pow, inv_pow, sq]
        field_simp
        linear_combination -4 * h2)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt (a + b) *
      (FnC.sqrt (a + b * FnC.csc (e + f * v)))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [S, hC.1] with v l1 l2
    have hv := Complex.slitPlane_ne_zero l1.1
    rw [hW]
    convert l2 using 1
    field_simp; ring
  refine ⟨?_, (p2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · repeat' apply And.intro
    all_goals first
      | exact p1
      | exact hw1
      | exact .inl hr
      | exact hF.1
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | (simp [hab]; done)
      | exact S.mono fun v hv => by
          simp [f0, h4, complexCot_ne hv.2.1 hv.2.2, Complex.slitPlane_ne_zero hv.1, complexSqrt_ne_zero hv.1]
  · have hc := S0.2.1
    have hs := S0.2.2
    have e1 := sq (a + b * FnC.csc (e + f * t))
    have e2 := sq (a + b)
    have hN : 1 - a * (a + b)⁻¹ * ((a + b) * (a + b * FnC.csc (e + f * t))⁻¹) =
        b * FnC.csc (e + f * t) * (a + b * FnC.csc (e + f * t))⁻¹ := by field_simp; ring
    rw [hN]
    generalize FnC.sqrt (a + b * FnC.csc (e + f * t)) = A at *
    generalize FnC.sqrt (a + b) = r at *
    rw [← e1, ← e2]
    simp only [FnC.csc, Complex.tan_eq_sin_div_cos]
    field_simp

theorem rule19_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule19, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = e', hd : env "d" = f at *
  obtain ⟨h1, a0, b0, f0, -⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hs := hF.1.1
  have hk := cosecant_varies f0 hs
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex, hv, ha, hb, hc, hd, hab, hab', a0], .inl ?_⟩
  · refine ((hk.const_mul (c := -(b * (a + b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab)))).const_add (b * (a + b)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd]; ring
  · refine ((hk.const_mul (c := -(b * (a + -b)⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero hab')))).const_add (-(b * (a + -b)⁻¹))).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd]; ring
  · refine ((hk.const_mul (c := -(b * a⁻¹)) (neg_ne_zero.2 (mul_ne_zero b0 (inv_ne_zero a0)))).const_add (0)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd]; ring

/-- RUBI 4.5.1.1 #18, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule19]) ellipticPi_supported_complex
    (fun E _ => rule19_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = e, env "d" = f at *
  obtain ⟨h1, a0, b0, f0, h3, h4⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h1 (by linear_combination (a + b) * h)
  have hr := slit_of_sqrt_ne h3 h4
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * FnC.csc (e + f * v) ∈ Complex.slitPlane ∧
      Complex.cos (e + f * v) ≠ 0 ∧ Complex.sin (e + f * v) ≠ 0 := by
    filter_upwards [hF.1.1, hF.1.2, hF.2, hC.1, hC.2.1] with v l1 l2 l5 l3 l4
    refine ⟨slit_of_sqrt_ne l2 (K.ne_of_closed_neg_one l5), fun h0 => ?_, l1⟩
    have h2 := cosecant_sq_of_cos h0
    refine mul_ne_zero (Complex.slitPlane_ne_zero l3) (Complex.slitPlane_ne_zero l4) ?_
    linear_combination (b ^ 2 * (a + b)⁻¹ * (a + -b)⁻¹) * h2
  have S0 := S.self_of_nhds
  have hk := cosecant_deriv S0.2.2
  have hAd := (hk.const_mul b).const_add a
  have qA := complexSqrt_ne_zero S0.1
  have hg : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 S0.2.1) (by fun_prop)
  have hg0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero S0.2.2 S0.2.1
  have hW' : HasDerivAt (fun v => (a + b * FnC.csc (e + f * v)) * (a + b)⁻¹) _ t :=
    hAd.mul_const (a + b)⁻¹
  have hW : ∀ v, (FnC.sqrt (a + b * FnC.csc (e + f * v)) * (FnC.sqrt (a + b))⁻¹) ^ 2 =
      (a + b * FnC.csc (e + f * v)) * (a + b)⁻¹ := fun v => by rw [mul_pow, inv_pow, sq, sq]
  obtain ⟨p1, p2⟩ := rootsPi_complex (n := (a + b) * a⁻¹) (m := (a + b) * (a + -b)⁻¹)
    (P := fun v => 2 * FnC.sqrt (a + b) * (f⁻¹ * a⁻¹) * Complex.tan (e + f * v))
    (M₁ := fun v => b * (1 + -FnC.csc (e + f * v)) * (a + b)⁻¹)
    (M₂ := fun v => -(b * (1 + FnC.csc (e + f * v)) * (a + -b)⁻¹))
    (C := 4 * b ^ 2 * (f⁻¹ ^ 2 * a⁻¹ ^ 2 * (a + -b)⁻¹))
    (hg.const_mul _)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h4)
      (mul_ne_zero (inv_ne_zero f0) (inv_ne_zero a0))) hg0)
    ((complexSqrt_differentiable (u := fun v => a + b * FnC.csc (e + f * v)) S0.1
      hAd.differentiableAt).mul_const _) hW hW'
    (mul_ne_zero qA (inv_ne_zero h4)) (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      refine ⟨l2, l3, ?_, by field_simp; ring, by field_simp; ring, ?_⟩
      · convert l4 using 1
        field_simp; ring
      · have h2 := tan_cosecant l1.2.1 l1.2.2
        simp only [mul_pow, inv_pow, sq]
        field_simp
        linear_combination -4 * h2)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt (a + b * FnC.csc (e + f * v)) *
      (FnC.sqrt (a + b))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hC.1] with v l2
    rw [hW]
    convert l2 using 1
    field_simp; ring
  refine ⟨?_, (p2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · repeat' apply And.intro
    all_goals first
      | exact p1
      | exact hw1
      | exact .inl hr
      | exact hF.1.1
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | (simp [hab, hab', a0, h4]; done)
      | exact S.mono fun v hv => by simp [f0, a0, complexCot_ne hv.2.1 hv.2.2]
  · have hc := S0.2.1
    have hs := S0.2.2
    have e2 := sq (a + b)
    have hN : 1 - (a + b) * a⁻¹ * ((a + b * FnC.csc (e + f * t)) * (a + b)⁻¹) =
        -(b * FnC.csc (e + f * t) * a⁻¹) := by field_simp; ring
    rw [hN]
    generalize FnC.sqrt (a + b * FnC.csc (e + f * t)) = A at *
    generalize FnC.sqrt (a + b) = r at *
    rw [← e2]
    simp only [FnC.csc, Complex.tan_eq_sin_div_cos]
    field_simp

end OSR.Rubi.S4_5_1_1
