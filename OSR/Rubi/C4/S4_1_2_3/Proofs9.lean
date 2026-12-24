module

public import OSR.Toolkit.EllipticPiFactor
public import OSR.Rubi.C4.S4_1_2_3.Stated4
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # RUBI 4.1.2.3 #10 and #18 over ℂ: EllipticPi -/

namespace OSR.Rubi.S4_1_2_3
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule10_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule10, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e', hf : env "f" = f, hg : env "g" = g at *
  obtain ⟨-, h1, h2, g0, f0, a0, b0, c0, d0⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hcd : c + d ≠ 0 := fun h => h2 (by linear_combination (c - d) * h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s h1
    exact right_ne_zero_of_mul (Complex.slitPlane_ne_zero (((sine_varies (e := e') f0 s).const_mul g0).slit
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2)))
  have hk := cosecant_varies f0 hs
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex, hv, ha, hb, hc, hd, he', hf, hg, hab, hcd], .inl ?_⟩
  · refine (cosecant_sq_varies f0 hs).congr_near (hs.mono fun v hv => ?_)
    simp [evalF, K.pow_two, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, hg, cot_cosecant hv]
  · refine ((hk.const_mul (c := a * (a + b)⁻¹) (mul_ne_zero a0 (inv_ne_zero hab))).const_add (b * (a + b)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, hg]; ring
  · refine ((hk.const_mul (c := c * (c + d)⁻¹) (mul_ne_zero c0 (inv_ne_zero hcd))).const_add (d * (c + d)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, hg]; ring

/-- RUBI 4.1.2.3 #10, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule10]) ellipticPi_supported_complex
    (fun E _ => rule10_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, h1, h2, g0, f0, a0, b0, c0, d0⟩ := hcs
  have hab : a + b ≠ 0 := fun h => h1 (by linear_combination (a - b) * h)
  have hcd : c + d ≠ 0 := fun h => h2 (by linear_combination (c - d) * h)
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have s2 : FnC.sqrt (2 : ℂ) ≠ 0 := fun h => by simpa [h] using sq 2
  have hg := hF.1.eventually_nhds.mono fun s h1 => (((sine_varies (e := e) f0 s).const_mul g0).slit
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2))
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0 :=
    hg.mono fun v hv => right_ne_zero_of_mul (Complex.slitPlane_ne_zero hv)
  have S : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      -Complex.cot (e + f * v) ^ 2 ∈ Complex.slitPlane ∧ Complex.cot (e + f * v) ≠ 0 := by
    filter_upwards [hs, hF.2.1, hC.1, hC.2.1] with v l0 l1 l2 l3
    refine ⟨l1.resolve_right fun h0 => Complex.slitPlane_ne_zero l3 ?_, l2,
      fun h0 => Complex.slitPlane_ne_zero l2 (by simp [h0])⟩
    simp only [FnC.csc]
    field_simp
    linear_combination h0
  have S0 := S.self_of_nhds
  have hs0 := hs.self_of_nhds
  have hc0 : Complex.cos (e + f * t) ≠ 0 := fun h => S0.2.2 (by simp [Complex.cot_eq_cos_div_sin, h])
  have hcot : DifferentiableAt ℂ (fun v => Complex.cot (e + f * v)) t := by
    simp only [Complex.cot_eq_cos_div_sin]
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) hs0
  have q1 := complexSqrt_ne_zero S0.1
  have q2 := complexSqrt_ne_zero S0.2.1
  have htan : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 hc0) (by fun_prop)
  have ht0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs0 hc0
  have hAd := ((cosecant_deriv hs0).const_mul a).const_add b
  have q3 := complexSqrt_ne_zero hC.2.1.self_of_nhds
  have q4 := complexSqrt_ne_zero hg.self_of_nhds
  obtain ⟨g1, g2, g3, g4⟩ := cosecantPi_complex (p := b) (q := a) (r := d) (s := c)
    (C := -(4 * g * ((c + d)⁻¹ * f⁻¹) ^ 2 * (a + b)⁻¹))
    (K := fun v => 2 * FnC.sqrt (-Complex.cot (e + f * v) ^ 2) * FnC.sqrt (g * Complex.sin (e + f * v)) *
      ((FnC.sqrt (a + b * Complex.sin (e + f * v)))⁻¹ * (Complex.tan (e + f * v) * ((c + d)⁻¹ * f⁻¹))) *
        FnC.sqrt ((b + a * FnC.csc (e + f * v)) * (a + b)⁻¹))
    (((((complexSqrt_differentiable
      (u := fun v => -Complex.cot (e + f * v) ^ 2) S0.2.1 (hcot.fun_pow 2).fun_neg).const_mul 2).fun_mul
        (complexSqrt_differentiable (u := fun v => g * Complex.sin (e + f * v)) hg.self_of_nhds
          (by fun_prop))).fun_mul
        (((complexSqrt_differentiable (u := fun v => a + b * Complex.sin (e + f * v)) S0.1
          (by fun_prop)).fun_inv q1).fun_mul (htan.mul_const _))).fun_mul (complexSqrt_differentiable
            (u := fun v => (b + a * FnC.csc (e + f * v)) * (a + b)⁻¹) hC.2.1.self_of_nhds
              (hAd.differentiableAt.mul_const _))) (by
      filter_upwards [S, hs] with v hv l3
      have l1 := Complex.slitPlane_ne_zero hv.1
      have l2 := hv.2.2
      have l4 : Complex.cos (e + f * v) ≠ 0 := fun h => l2 (by simp [Complex.cot_eq_cos_div_sin, h])
      simp only [mul_pow, inv_pow, sq]
      simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, FnC.csc]
      have l5 := mul_inv_cancel₀ l1
      field_simp
      linear_combination -4 * l5)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero q2) q4) (mul_ne_zero (inv_ne_zero q1)
      (mul_ne_zero ht0 (mul_ne_zero (inv_ne_zero hcd) (inv_ne_zero f0))))) q3)
    (by rwa [add_comm]) (by rwa [add_comm])
    (by filter_upwards [hs, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4 using
          ⟨l1, l2, by rwa [add_comm b a], by rwa [add_comm d c]⟩)
  simp only [add_comm b a, add_comm d c] at g3 g4
  refine ⟨?_, g4.congr_deriv ?_⟩
  · repeat' apply And.intro
    all_goals first
      | exact g3
      | exact g2
      | exact hs
      | exact g1.mono fun v hv => .inl hv
      | exact hC.1.mono fun v hv => .inl (by simpa using hv)
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1
      | exact hg.mono fun v hv => .inl hv
      | (simp [hab, hcd, s2]; done)
      | exact S.mono fun v hv => by
          simp [f0, hcd, hv.2.2, complexSqrt_ne_zero hv.1]
  · have hD' : d + c * FnC.csc (e + f * t) ≠ 0 :=
      left_ne_zero_of_mul (Complex.slitPlane_ne_zero hC.2.2.self_of_nhds)
    have hD : c + d * Complex.sin (e + f * t) ≠ 0 := fun h => hD' (by
      simp only [FnC.csc]; field_simp; linear_combination h)
    have e2 : d + c * FnC.csc (e + f * t) = (c + d * Complex.sin (e + f * t)) * (Complex.sin (e + f * t))⁻¹ := by
      simp only [FnC.csc]; field_simp; ring
    rw [e2]
    generalize FnC.sqrt (-Complex.cot (e + f * t) ^ 2) = R at *
    generalize FnC.sqrt (a + b * Complex.sin (e + f * t)) = A at *
    generalize FnC.sqrt (g * Complex.sin (e + f * t)) = G at *
    generalize FnC.sqrt ((b + a * FnC.csc (e + f * t)) * (a + b)⁻¹) = B at *
    simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, FnC.csc]
    field_simp

theorem rule18_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule18.conditions rule18.body rule18.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule18, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e',
    hf : env "f" = f at *
  obtain ⟨h1, h2, h3, h⟩ := hcs
  have a0 : a ≠ 0 := by simp_all
  have b0 : b ≠ 0 := by simp_all
  have f0 : f ≠ 0 := by simp_all
  have n0 : c ≠ 0 := by simp_all
  have hdet : b * c + -(a * d) ≠ 0 := h1
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hk := sine_varies (e := e') f0
  have hA : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s hs
    exact Complex.slitPlane_ne_zero ((((hk s).const_mul b0).const_add a).slit
      (.of_forall fun v => by fun_prop) hs)
  simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hA.mono fun v hv => by
      simp [DefinedF, evalF, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, hv, hcd, hcd', n0], .inl ?_⟩
  · refine (((hk t).ratio (α := 1) (β := -1) (γ := a) (δ := b) (fun h => hab (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero hcd)))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine (((hk t).ratio (α := 1) (β := 1) (γ := a) (δ := b) (fun h => hab' (by linear_combination h))
      hA).const_mul (mul_ne_zero hdet (inv_ne_zero hcd'))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine (((hk t).ratio (α := 0) (β := 1) (γ := a) (δ := b) (fun h => a0 (by linear_combination h))
      hA).const_mul (mul_ne_zero hdet ((inv_ne_zero n0)))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.3 #18, over ℂ. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule18]) ellipticPi_supported_complex
    (fun E _ => rule18_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, h⟩ := hcs
  have f0 : f ≠ 0 := by simp_all
  have n0 : c ≠ 0 := by simp_all
  have hdet : a * d + -(b * c) ≠ 0 := fun h => h1 (by linear_combination -h)
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hab' : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hr : (a + b) * (c + d)⁻¹ ∈ Complex.slitPlane := by
    exact slit_of_sqrt_ne (h.2.2.2.2.2.1.2.imp_right fun h => by simpa using h) h.2.2.2.2.2.2
  have qr := complexSqrt_ne_zero hr
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧ Complex.cos (e + f * v) ≠ 0 ∧ Complex.sin (e + f * v) ≠ 0 := by
    filter_upwards [hF.1, hF.2.1, hF.2.2, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4 l5 l6
    have l3 := K.ne_of_closed_neg_one (l3.imp_left fun h => mul_ne_zero h.1 h.2)
    refine ⟨l1.resolve_right fun h0 => Complex.slitPlane_ne_zero l4 (by simp [h0]),
      slit_of_sqrt_ne l2 (right_ne_zero_of_mul l3), fun h0 => ?_, left_ne_zero_of_mul l3⟩
    have := Complex.sin_sq_add_cos_sq (e + f * v)
    refine mul_ne_zero (Complex.slitPlane_ne_zero l4) (Complex.slitPlane_ne_zero l5) ?_
    rw [h0] at this
    linear_combination -((a * d + -(b * c)) * (b * c + -(a * d)) * ((a + b * Complex.sin (e + f * v))⁻¹ *
      (c + d)⁻¹) * ((a + b * Complex.sin (e + f * v))⁻¹ * (c + -d)⁻¹)) * this
  have S0 := S.self_of_nhds
  have hk : HasDerivAt (fun v => Complex.sin (e + f * v)) (f * Complex.cos (e + f * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul f).const_add e).csin
  have hw : DifferentiableAt ℂ (fun v => FnC.sqrt ((a + b) * (c + d)⁻¹) *
      FnC.sqrt (c + d * Complex.sin (e + f * v)) * (FnC.sqrt (a + b * Complex.sin (e + f * v)))⁻¹) t :=
    ((complexSqrt_differentiable (u := fun v => c + d * Complex.sin (e + f * v)) S0.2.1
      (by fun_prop)).const_mul _).fun_mul ((complexSqrt_differentiable
        (u := fun v => a + b * Complex.sin (e + f * v)) S0.1 (by fun_prop)).fun_inv
          (complexSqrt_ne_zero S0.1))
  have hW : ∀ v, (FnC.sqrt ((a + b) * (c + d)⁻¹) * FnC.sqrt (c + d * Complex.sin (e + f * v)) *
      (FnC.sqrt (a + b * Complex.sin (e + f * v)))⁻¹) ^ 2 =
      (a + b) * (c + d)⁻¹ * (c + d * Complex.sin (e + f * v)) * (a + b * Complex.sin (e + f * v))⁻¹ :=
    fun v => by rw [mul_pow, mul_pow, inv_pow, sq, sq, sq]
  have hN : ∀ v, a + b * Complex.sin (e + f * v) ≠ 0 → 1 - a * (c + d) * ((a + b)⁻¹ * c⁻¹) * ((a + b) *
      (c + d)⁻¹ * (c + d * Complex.sin (e + f * v)) * (a + b * Complex.sin (e + f * v))⁻¹) =
      (b * c + -(a * d)) * Complex.sin (e + f * v) * ((a + b * Complex.sin (e + f * v))⁻¹ * c⁻¹) := fun v hv => by
    field_simp; ring
  obtain ⟨p1, p2⟩ := twoRootsPi_complex (n := a * (c + d) * ((a + b)⁻¹ * c⁻¹)) (σ := 1)
    (c₁ := -(2 * ((FnC.sqrt ((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * c⁻¹))))
    (g := fun v => (Complex.cos (e + f * v))⁻¹) rfl hab hab' hcd hcd' hdet
    (neg_ne_zero.2 (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero qr) (mul_ne_zero (inv_ne_zero f0) (inv_ne_zero n0)))))
    hk (DifferentiableAt.fun_inv (by fun_prop) S0.2.2.1) (inv_ne_zero S0.2.2.1) hw hW (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      refine ⟨Complex.slitPlane_ne_zero l1.2.1, ?_, l2, l3, ?_⟩
      · have := Complex.sin_sq_add_cos_sq (e + f * v)
        have hc := l1.2.2.1
        field_simp
        linear_combination -this
      · rw [hN v (Complex.slitPlane_ne_zero l1.1)]; exact l4)
  have hw1 : ∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt ((a + b) * (c + d)⁻¹) *
      FnC.sqrt (c + d * Complex.sin (e + f * v)) * (FnC.sqrt (a + b * Complex.sin (e + f * v)))⁻¹) ^ 2 ∈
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
      | exact S.mono fun v hv => .inl hv.1
      | exact S.mono fun v hv => .inl hv.2.1
      | (simp [hab, hab', hcd, hcd', n0]; done)
      | exact S.mono fun v hv => by
          simp [hab, hab', hcd, hcd', n0, f0, qr, hv.2.2, Complex.slitPlane_ne_zero hv.1,
            complexSqrt_ne_zero hv.1, complexSqrt_ne_zero hv.2.1]
  · have A0 := Complex.slitPlane_ne_zero S0.1
    have qA := complexSqrt_ne_zero S0.1
    have qC := complexSqrt_ne_zero S0.2.1
    have hc := S0.2.2.1
    have hs := S0.2.2.2
    rw [hN t A0]
    have e1 := sq (a + b * Complex.sin (e + f * t))
    have e2 := sq ((a + b) * (c + d)⁻¹)
    generalize FnC.sqrt (a + b * Complex.sin (e + f * t)) = A at *
    generalize FnC.sqrt (c + d * Complex.sin (e + f * t)) = Q at *
    generalize FnC.sqrt ((a + b) * (c + d)⁻¹) = r at *
    rw [← e1, ← e2]
    have hD : b * c + -(a * d) = -(a * d + -(b * c)) := by ring
    try rw [hD]
    generalize a * d + -(b * c) = D at *
    field_simp

end OSR.Rubi.S4_1_2_3
