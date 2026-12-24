module

public import OSR.Toolkit.EllipticPiFactor
public import OSR.Rubi.C4.S4_5_2_2.Stated4
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # RUBI 4.5.2.2 #24 and #33 over ℂ: EllipticPi -/

namespace OSR.Rubi.S4_5_2_2
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule24_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule24.conditions rule24.body rule24.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule24, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e', hf : env "f" = f at *
  obtain ⟨-, h1, h2, f0, a0, b0, c0, d0⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hcd : c + d ≠ 0 := fun h => h2 (by linear_combination (c - d) * h)
  have hs := hF.1
  have hk := cosecant_varies f0 hs
  simp only [rule24, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex, hv, ha, hb, hc, hd, he', hf, hab, hcd], .inl ?_⟩
  · refine (cosecant_sq_varies f0 hs).congr_near (hs.mono fun v hv => ?_)
    simp [evalF, K.pow_two, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, cot_cosecant hv]
  · refine ((hk.const_mul (c := b * (a + b)⁻¹) (mul_ne_zero b0 (inv_ne_zero hab))).const_add (a * (a + b)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := d * (c + d)⁻¹) (mul_ne_zero d0 (inv_ne_zero hcd))).const_add (c * (c + d)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring

/-- RUBI 4.5.2.2 #24, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule24]) ellipticPi_supported_complex
    (fun E _ => rule24_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule24, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨-, h1, h2, f0, a0, b0, c0, d0⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hcd : c + d ≠ 0 := fun h => h2 (by linear_combination (c - d) * h)
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have s2 : FnC.sqrt (2 : ℂ) ≠ 0 := fun h => by simpa [h] using sq 2
  have hs := hF.1
  have S : ∀ᶠ v in 𝓝 t, a + b * FnC.csc (e + f * v) ∈ Complex.slitPlane ∧
      -Complex.cot (e + f * v) ^ 2 ∈ Complex.slitPlane ∧ Complex.cot (e + f * v) ≠ 0 := by
    filter_upwards [hF.2.1.1.2, hC.1, hC.2.1] with v l1 l2 l3
    exact ⟨l1.resolve_right fun h0 => Complex.slitPlane_ne_zero l3 (by simp [h0]), l2,
      fun h0 => Complex.slitPlane_ne_zero l2 (by simp [h0])⟩
  have S0 := S.self_of_nhds
  have hs0 := hs.self_of_nhds
  have hcot : DifferentiableAt ℂ (fun v => Complex.cot (e + f * v)) t := by
    simp only [Complex.cot_eq_cos_div_sin]
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hs0
  have q1 := complexSqrt_ne_zero S0.1
  have q2 := complexSqrt_ne_zero S0.2.1
  have hAd := ((cosecant_deriv hs0).const_mul b).const_add a
  have q3 := complexSqrt_ne_zero hC.2.1.self_of_nhds
  obtain ⟨g1, g2, g3, g4⟩ := cosecantPi_complex (p := a) (q := b) (r := c) (s := d)
    (C := -(4 * ((c + d)⁻¹ * f⁻¹) ^ 2 * (a + b)⁻¹))
    (K := fun v => -(2 * Complex.cot (e + f * v) * ((FnC.sqrt (-Complex.cot (e + f * v) ^ 2))⁻¹ *
      ((FnC.sqrt (a + b * FnC.csc (e + f * v)))⁻¹ * ((c + d)⁻¹ * f⁻¹))) *
        FnC.sqrt ((a + b * FnC.csc (e + f * v)) * (a + b)⁻¹)))
    (((hcot.const_mul 2).fun_mul (((complexSqrt_differentiable
      (u := fun v => -Complex.cot (e + f * v) ^ 2) S0.2.1 (hcot.fun_pow 2).fun_neg).fun_inv q2).fun_mul
        (((complexSqrt_differentiable (u := fun v => a + b * FnC.csc (e + f * v)) S0.1
          hAd.differentiableAt).fun_inv q1).mul_const _))).fun_mul (complexSqrt_differentiable
            (u := fun v => (a + b * FnC.csc (e + f * v)) * (a + b)⁻¹) hC.2.1.self_of_nhds
              (hAd.differentiableAt.mul_const _))).fun_neg (S.mono fun v hv => by
      have l1 := Complex.slitPlane_ne_zero hv.1
      have l2 := hv.2.2
      simp only [neg_sq, mul_pow, inv_pow, sq]
      field_simp
      norm_num)
    (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero S0.2.2) (mul_ne_zero (inv_ne_zero q2)
      (mul_ne_zero (inv_ne_zero q1) (mul_ne_zero (inv_ne_zero hcd) (inv_ne_zero f0))))) q3)) hab hcd
    (by filter_upwards [hs, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4 using ⟨l1, l2, l3, l4⟩)
  refine ⟨?_, (g4.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · repeat' apply And.intro
    all_goals first
      | exact g3
      | exact g2
      | exact hs
      | exact g1.mono fun v hv => .inl hv
      | exact hC.1.mono fun v hv => .inl (by simpa using hv)
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | (simp [hab, hcd, s2]; done)
      | exact S.mono fun v hv => by
          simp [f0, hcd, complexSqrt_ne_zero hv.1, complexSqrt_ne_zero hv.2.1]
  · have e1 := sq (-Complex.cot (e + f * t) ^ 2)
    have hD := Complex.slitPlane_ne_zero hC.2.2.self_of_nhds
    have hD' : c + d * FnC.csc (e + f * t) ≠ 0 := left_ne_zero_of_mul hD
    generalize FnC.sqrt (-Complex.cot (e + f * t) ^ 2) = R at *
    generalize FnC.sqrt (a + b * FnC.csc (e + f * t)) = A at *
    generalize FnC.sqrt ((a + b * FnC.csc (e + f * t)) * (a + b)⁻¹) = B at *
    field_simp
    rw [e1]
    try ring

theorem rule33_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule33.conditions rule33.body rule33.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule33, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e',
    hf : env "f" = f at *
  obtain ⟨h1, h2, h3, h⟩ := hcs
  have a0 : a ≠ 0 := by simp_all
  have b0 : b ≠ 0 := by simp_all
  have f0 : f ≠ 0 := by simp_all
  have n0 : d ≠ 0 := by simp_all
  have hdet : b * c + -(a * d) ≠ 0 := h1
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hs := hF.1.1
  have hk : ∀ᶠ s in 𝓝 t, Varies s fun v => FnC.csc (e' + f * v) :=
    hs.eventually_nhds.mono fun s hs => cosecant_varies f0 hs
  have hA : ∀ᶠ v in 𝓝 t, a + b * FnC.csc (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.2.eventually_nhds, hk, hs.eventually_nhds] with s h1 h2 h3
    exact Complex.slitPlane_ne_zero (((h2.const_mul b0).const_add a).slit
      (h3.mono fun v hv => ((cosecant_deriv hv).differentiableAt.const_mul b).const_add a) h1)
  simp only [rule33, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨(hA.and hs).mono fun v ⟨hv, hv'⟩ => by
      simp [DefinedF, evalF, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, hv, hv', hcd, hcd', n0], .inl ?_⟩
  · refine ((hk.self_of_nhds.ratio (α := 1) (β := -1) (γ := a) (δ := b) (fun h => hab (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero hcd)))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine ((hk.self_of_nhds.ratio (α := 1) (β := 1) (γ := a) (δ := b) (fun h => hab' (by linear_combination h))
      hA).const_mul (mul_ne_zero hdet (inv_ne_zero hcd'))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine ((hk.self_of_nhds.ratio (α := 1) (β := 0) (γ := a) (δ := b) (fun h => b0 (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero n0)))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring

/-- RUBI 4.5.2.2 #33, over ℂ. -/
theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule33]) ellipticPi_supported_complex
    (fun E _ => rule33_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule33, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, h⟩ := hcs
  have f0 : f ≠ 0 := by simp_all
  have n0 : d ≠ 0 := by simp_all
  have hdet : a * d + -(b * c) ≠ 0 := fun h => h1 (by linear_combination -h)
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hr : (a + b) * (c + d)⁻¹ ∈ Complex.slitPlane := by
    exact slit_of_sqrt_ne (h.2.2.2.2.2.1.2.imp_right fun h => by simpa using h) h.2.2.2.2.2.2
  have qr := complexSqrt_ne_zero hr
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * FnC.csc (e + f * v) ∈ Complex.slitPlane ∧
      c + d * FnC.csc (e + f * v) ∈ Complex.slitPlane ∧ Complex.cos (e + f * v) ≠ 0 ∧ Complex.sin (e + f * v) ≠ 0 := by
    filter_upwards [hF.1.2, hF.2.1.2, hF.2.2, hC.1, hC.2.1, hF.1.1] with v l1 l2 l3 l4 l5 l6
    have l3 := K.ne_of_closed_neg_one l3
    refine ⟨l1.resolve_right fun h0 => Complex.slitPlane_ne_zero l4 (by simp [h0]),
      slit_of_sqrt_ne l2 l3, fun h0 => ?_, l6⟩
    have := Complex.sin_sq_add_cos_sq (e + f * v)
    have hc : FnC.csc (e + f * v) ^ 2 = 1 := by
      rw [h0] at this
      have : Complex.sin (e + f * v) ^ 2 = 1 := by linear_combination this
      simp [FnC.csc, this]
    refine mul_ne_zero (Complex.slitPlane_ne_zero l4) (Complex.slitPlane_ne_zero l5) ?_
    linear_combination -((a * d + -(b * c)) * (b * c + -(a * d)) * ((a + b * FnC.csc (e + f * v))⁻¹ *
      (c + d)⁻¹) * ((a + b * FnC.csc (e + f * v))⁻¹ * (c + -d)⁻¹)) * hc
  have S0 := S.self_of_nhds
  have hk := cosecant_deriv S0.2.2.2
  have hw : DifferentiableAt ℂ (fun v => FnC.sqrt ((a + b) * (c + d)⁻¹) *
      FnC.sqrt (c + d * FnC.csc (e + f * v)) * (FnC.sqrt (a + b * FnC.csc (e + f * v)))⁻¹) t :=
    ((complexSqrt_differentiable (u := fun v => c + d * FnC.csc (e + f * v)) S0.2.1
      ((hk.differentiableAt.const_mul d).const_add c)).const_mul _).fun_mul ((complexSqrt_differentiable
        (u := fun v => a + b * FnC.csc (e + f * v)) S0.1 ((hk.differentiableAt.const_mul b).const_add a)).fun_inv
          (complexSqrt_ne_zero S0.1))
  have hW : ∀ v, (FnC.sqrt ((a + b) * (c + d)⁻¹) * FnC.sqrt (c + d * FnC.csc (e + f * v)) *
      (FnC.sqrt (a + b * FnC.csc (e + f * v)))⁻¹) ^ 2 =
      (a + b) * (c + d)⁻¹ * (c + d * FnC.csc (e + f * v)) * (a + b * FnC.csc (e + f * v))⁻¹ :=
    fun v => by rw [mul_pow, mul_pow, inv_pow, sq, sq, sq]
  have hN : ∀ v, a + b * FnC.csc (e + f * v) ≠ 0 → 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * ((a + b) *
      (c + d)⁻¹ * (c + d * FnC.csc (e + f * v)) * (a + b * FnC.csc (e + f * v))⁻¹) =
      (a * d + -(b * c)) * ((a + b * FnC.csc (e + f * v))⁻¹ * d⁻¹) := fun v hv => by
    field_simp; ring
  obtain ⟨p1, p2⟩ := twoRootsPi_complex (n := b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (σ := -1)
    (c₁ := -(2 * ((FnC.sqrt ((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹))))
    (g := fun v => Complex.tan (e + f * v)) rfl hab hab' hcd hcd' hdet
    (neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero qr) (mul_ne_zero (inv_ne_zero f0) (inv_ne_zero n0)))))
    hk (DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 S0.2.2.1) (by fun_prop))
    (by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero S0.2.2.2 S0.2.2.1) hw hW (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      refine ⟨Complex.slitPlane_ne_zero l1.2.1, ?_, l2, l3, ?_⟩
      · have := Complex.sin_sq_add_cos_sq (e + f * v)
        have hc := l1.2.2.1
        have hs := l1.2.2.2
        simp only [FnC.csc, Complex.tan_eq_sin_div_cos]
        field_simp
        linear_combination this
      · rw [hN v (Complex.slitPlane_ne_zero l1.1)]; exact l4)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt ((a + b) * (c + d)⁻¹) *
      FnC.sqrt (c + d * FnC.csc (e + f * v)) * (FnC.sqrt (a + b * FnC.csc (e + f * v)))⁻¹) ^ 2 ∈
        Complex.slitPlane := by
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
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact hF.1.1
      | exact S.mono fun v hv => .inl hv.1
      | exact S.mono fun v hv => .inl hv.2.1
      | (simp [hab, hab', hcd, hcd', n0]; done)
      | exact S.mono fun v hv => by
          simp [hab, hab', hcd, hcd', n0, f0, qr, hv.2.2.1, hv.2.2.2, complexCot_ne hv.2.2.1 hv.2.2.2, Complex.slitPlane_ne_zero hv.1,
            complexSqrt_ne_zero hv.1, complexSqrt_ne_zero hv.2.1]
  · have A0 := Complex.slitPlane_ne_zero S0.1
    have qA := complexSqrt_ne_zero S0.1
    have qC := complexSqrt_ne_zero S0.2.1
    have hc := S0.2.2.1
    have hs := S0.2.2.2
    rw [hN t A0]
    have e1 := sq (a + b * FnC.csc (e + f * t))
    have e2 := sq ((a + b) * (c + d)⁻¹)
    generalize FnC.sqrt (a + b * FnC.csc (e + f * t)) = A at *
    generalize FnC.sqrt (c + d * FnC.csc (e + f * t)) = Q at *
    generalize FnC.sqrt ((a + b) * (c + d)⁻¹) = r at *
    rw [← e1, ← e2]
    simp only [FnC.csc, Complex.tan_eq_sin_div_cos]
    have hD : b * c + -(a * d) = -(a * d + -(b * c)) := by ring
    try rw [hD]
    generalize a * d + -(b * c) = D at *
    field_simp

end OSR.Rubi.S4_5_2_2
