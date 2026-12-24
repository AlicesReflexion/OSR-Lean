module

public import OSR.Toolkit.EllipticPiFactor
public import OSR.Rubi.C4.S4_1_2_1.Stated4
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # RUBI 4.1.2.1 #75, #76, and #78 over ℂ: EllipticPi -/

namespace OSR.Rubi.S4_1_2_1
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivative for #76; #75 has the same result with its positive factors written differently. -/
theorem rule77_core {b c d e f t : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (hcd : c + d ≠ 0) (hcd' : c + -d ≠ 0) (hr : (c + d) * b⁻¹ ∈ Complex.slitPlane)
    (S : ∀ᶠ v in 𝓝 t, b * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c * (1 + -FnC.csc (e + f * v)) * (c + d)⁻¹ ∈ Complex.slitPlane ∧
      c * (1 + FnC.csc (e + f * v)) * (c + -d)⁻¹ ∈ Complex.slitPlane ∧
      -(c * FnC.csc (e + f * v) * d⁻¹) ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0 ∧ Complex.cos (e + f * v) ≠ 0) ∧
    (∀ᶠ v in 𝓝 t, 1 - (FnC.sqrt (c + d * Complex.sin (e + f * v)) *
      (FnC.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (FnC.sqrt ((c + d) * b⁻¹))⁻¹) ^ 2 ∈
        Complex.slitPlane) ∧
    (∀ᶠ v in 𝓝 t, Heads.ComplexEllipticPiDomain ((c + d) * d⁻¹)
      (FnC.arcsin (FnC.sqrt (c + d * Complex.sin (e + f * v)) *
        (FnC.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (FnC.sqrt ((c + d) * b⁻¹))⁻¹))
      ((-d + -c) * (c + -d)⁻¹)) ∧
    HasDerivAt (fun v => 2 * b * Complex.tan (e + f * v) * (f⁻¹ * d⁻¹) * FnC.sqrt ((c + d) * b⁻¹) *
        FnC.sqrt (c * (1 + FnC.csc (e + f * v)) * (c + -d)⁻¹) *
        FnC.sqrt (c * (1 + -FnC.csc (e + f * v)) * (c + d)⁻¹) *
        Heads.complexEllipticPi ((c + d) * d⁻¹)
          (FnC.arcsin (FnC.sqrt (c + d * Complex.sin (e + f * v)) *
            (FnC.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (FnC.sqrt ((c + d) * b⁻¹))⁻¹))
          ((-d + -c) * (c + -d)⁻¹))
      (FnC.sqrt (b * Complex.sin (e + f * t)) * (FnC.sqrt (c + d * Complex.sin (e + f * t)))⁻¹) t := by
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have qr := complexSqrt_ne_zero hr
  have hsc : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ≠ 0 ∧ Complex.cos (e + f * v) ≠ 0 := by
    filter_upwards [S] with v l
    refine ⟨right_ne_zero_of_mul (Complex.slitPlane_ne_zero l.1), fun h0 => ?_⟩
    have h2 := cosecant_sq_of_cos h0
    refine mul_ne_zero (Complex.slitPlane_ne_zero l.2.2.1) (Complex.slitPlane_ne_zero l.2.2.2.1) ?_
    linear_combination -(c ^ 2 * (c + d)⁻¹ * (c + -d)⁻¹) * h2
  have S0 := S.self_of_nhds
  have hs0 := hsc.self_of_nhds.1
  have hc0 := hsc.self_of_nhds.2
  have hk : HasDerivAt (fun v => Complex.sin (e + f * v)) (f * Complex.cos (e + f * t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul f).const_add e).csin
  have hg : DifferentiableAt ℂ (fun v => Complex.tan (e + f * v)) t :=
    DifferentiableAt.comp (g := Complex.tan) (f := fun v => e + f * v) t
      (Complex.differentiableAt_tan.2 hc0) (by fun_prop)
  have hg0 : Complex.tan (e + f * t) ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs0 hc0
  have q1 := complexSqrt_ne_zero S0.1
  have q2 := complexSqrt_ne_zero S0.2.1
  have hW : ∀ v, (FnC.sqrt (c + d * Complex.sin (e + f * v)) *
      (FnC.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (FnC.sqrt ((c + d) * b⁻¹))⁻¹) ^ 2 =
      (c + d * Complex.sin (e + f * v)) * (b * Complex.sin (e + f * v))⁻¹ * ((c + d) * b⁻¹)⁻¹ :=
    fun v => by rw [mul_pow, mul_pow, inv_pow, inv_pow, sq, sq, sq]
  have hW' := (((hk.const_mul d).const_add c).fun_mul
    ((hk.const_mul b).fun_inv (mul_ne_zero hb hs0))).mul_const ((c + d) * b⁻¹)⁻¹
  have hM : ∀ᶠ v in 𝓝 t, c * (1 + -FnC.csc (e + f * v)) * (c + d)⁻¹ = 1 -
      (c + d * Complex.sin (e + f * v)) * (b * Complex.sin (e + f * v))⁻¹ * ((c + d) * b⁻¹)⁻¹ := by
    filter_upwards [hsc] with v hv
    have hs := hv.1
    simp only [FnC.csc]; field_simp; ring
  obtain ⟨p1, p2⟩ := rootsPi_complex (n := (c + d) * d⁻¹) (m := (-d + -c) * (c + -d)⁻¹)
    (P := fun v => 2 * b * (f⁻¹ * d⁻¹) * FnC.sqrt ((c + d) * b⁻¹) * Complex.tan (e + f * v))
    (M₁ := fun v => c * (1 + -FnC.csc (e + f * v)) * (c + d)⁻¹)
    (M₂ := fun v => c * (1 + FnC.csc (e + f * v)) * (c + -d)⁻¹)
    (C := -(4 * b * c ^ 2 * (f⁻¹ ^ 2 * d⁻¹ ^ 2 * (c + -d)⁻¹)))
    (hg.const_mul _)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb)
      (mul_ne_zero (inv_ne_zero hf) (inv_ne_zero hd))) qr) hg0)
    (((complexSqrt_differentiable (u := fun v => c + d * Complex.sin (e + f * v)) S0.2.1
      (by fun_prop)).fun_mul ((complexSqrt_differentiable (u := fun v => b * Complex.sin (e + f * v))
        S0.1 (by fun_prop)).fun_inv q1)).mul_const _) hW hW'
    (mul_ne_zero (mul_ne_zero q2 (inv_ne_zero q1)) (inv_ne_zero qr)) (by
      filter_upwards [S, hsc, hM] with v l hv l1
      have hs := hv.1
      refine ⟨l.2.2.1, l.2.2.2.1, ?_, l1, ?_, ?_⟩
      · convert l.2.2.2.2 using 1
        simp only [FnC.csc]; field_simp; ring
      · simp only [FnC.csc]; field_simp; ring
      · have h2 := tan_cosecant hv.2 hs
        simp only [mul_pow, inv_pow, sq]
        field_simp
        linear_combination 4 * h2)
  refine ⟨hsc, ?_, p1, (p2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)⟩
  · filter_upwards [S, hM] with v l l1
    rw [hW, ← l1]; exact l.2.2.1
  · have hN : 1 - (c + d) * d⁻¹ * ((c + d * Complex.sin (e + f * t)) *
        (b * Complex.sin (e + f * t))⁻¹ * ((c + d) * b⁻¹)⁻¹) = -(c * (d * Complex.sin (e + f * t))⁻¹) := by
      field_simp; ring
    rw [hN]
    have e1 := sq (b * Complex.sin (e + f * t))
    have e3 := sq ((c + d) * b⁻¹)
    generalize FnC.sqrt (b * Complex.sin (e + f * t)) = B at *
    generalize FnC.sqrt (c + d * Complex.sin (e + f * t)) = Q at *
    generalize FnC.sqrt ((c + d) * b⁻¹) = r at *
    simp only [Complex.tan_eq_sin_div_cos]
    have hB : (d * (f * Complex.cos (e + f * t)) * (b * Complex.sin (e + f * t))⁻¹ +
        (c + d * Complex.sin (e + f * t)) * (-(b * (f * Complex.cos (e + f * t))) /
          (b * Complex.sin (e + f * t)) ^ 2)) = -(c * f * Complex.cos (e + f * t)) /
            (b * Complex.sin (e + f * t) ^ 2) := by field_simp; ring
    rw [hB, ← e3]
    field_simp

theorem rule77_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule77.conditions rule77.body rule77.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule77, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e', hf : env "f" = f at *
  obtain ⟨h3, -, b0, f0, c0, d0⟩ := hcs
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s h1
    exact right_ne_zero_of_mul (Complex.slitPlane_ne_zero (((sine_varies (e := e') f0 s).const_mul b0).slit
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2)))
  have hk := cosecant_varies f0 hs
  simp only [rule77, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex, hv, hb, hc, hd, he', hf, hcd, hcd', d0], .inl ?_⟩
  · refine ((hk.const_mul (c := -(c * (c + d)⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero hcd)))).const_add (c * (c + d)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := c * (c + -d)⁻¹) (mul_ne_zero c0 (inv_ne_zero hcd'))).const_add (c * (c + -d)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := -(c * d⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero d0)))).const_add (0)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.1 #76, over ℂ. -/
theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule77]) ellipticPi_supported_complex
    (fun E _ => rule77_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule77, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h3, h, b0, f0, c0, d0⟩ := hcs
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hr : (c + d) * b⁻¹ ∈ Complex.slitPlane := by
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := (c + d) * b⁻¹)
      (by simpa [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] using h.2.1)
      (by have := h.2.2
          simp [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] at this ⊢; linarith)
    exact hr ▸ ofReal_slit r0
  have hs := hF.1.eventually_nhds.mono fun s h1 => (((sine_varies (e := e) f0 s).const_mul b0).slit
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2))
  have S := hs.and ((hF.2.1.and hF.2.2).mono fun v hv =>
    slit_of_sqrt_ne hv.1 (K.ne_of_closed_neg_one hv.2)) |>.and (hC.1.and (hC.2.1.and hC.2.2))
  have qr := complexSqrt_ne_zero hr
  obtain ⟨g1, g2, g3, g4⟩ := rule77_core (e := e) (t := t) b0 c0 d0 f0 hcd hcd' hr
    (S.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2.1, hv.2.2.2⟩)
  refine ⟨?_, g4⟩
  repeat' apply And.intro
  all_goals first
    | exact g3
    | exact g2
    | exact .inl hr
    | exact hC.1.mono fun v hv => .inl hv
    | exact hC.2.1.mono fun v hv => .inl hv
    | exact S.mono fun v hv => .inl hv.1.1
    | exact S.mono fun v hv => .inl hv.1.2
    | exact g1.mono fun v hv => hv.1
    | exact g1.mono fun v hv => hv.2
    | (simp [hcd, hcd', b0, d0, f0, qr]; done)
    | exact S.mono fun v hv => .inl (complexSqrt_ne_zero hv.1.1)

/-- The constant factors of #75 and #76 agree for real `c` and `d`. -/
theorem rule76_factor {c d r : ℝ} (hr : 0 < r) (hc : c ≠ 0) (hcd : d ^ 2 < c ^ 2) :
    0 < c / (c + d) ∧ 0 < c / (c - d) ∧
      c * √((c + d) / r * (c + d)) * (√(c ^ 2 - d ^ 2))⁻¹ =
        (c + d) / r * √r * (√(c / (c + d)) * √(c / (c - d))) := by
  have hd := abs_lt.1 (sq_lt_sq.1 hcd)
  have h : 0 < c / (c + d) ∧ 0 < c / (c - d) ∧ c * |c + d| = (c + d) * |c| := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_neg h] at hd ⊢
      have h1 : c + d < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h h1, div_pos_of_neg_of_neg h (by linarith), by
        rw [abs_of_neg h1]; ring⟩
    · rw [abs_of_pos h] at hd ⊢
      have h1 : 0 < c + d := by linarith
      exact ⟨div_pos h h1, div_pos h (by linarith), by rw [abs_of_pos h1]; ring⟩
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : c + d ≠ 0 := fun h0 => by rw [h0, div_zero] at h; exact lt_irrefl _ h.1
  have h2 : c - d ≠ 0 := fun h0 => by rw [h0, div_zero] at h; exact lt_irrefl _ h.2.1
  have hD : 0 < c ^ 2 - d ^ 2 := by linarith
  rw [← Real.sqrt_mul h.1.le, show c / (c + d) * (c / (c - d)) = c ^ 2 / (c ^ 2 - d ^ 2) by
    field_simp; ring, Real.sqrt_div (sq_nonneg c), Real.sqrt_sq_eq_abs,
    show (c + d) / r * (c + d) = (c + d) ^ 2 / r by ring, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq_eq_abs]
  have q1 := (Real.sqrt_pos.2 hr).ne'
  have q2 := (Real.sqrt_pos.2 hD).ne'
  have q3 := Real.sq_sqrt hr.le
  field_simp
  rw [q3]
  linear_combination r * h.2.2

theorem rule76_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule76.conditions rule76.body rule76.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule76, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs hF
  generalize hb : env "b" = b, hc : env "c" = c, hd : env "d" = d, he' : env "e" = e', hf : env "f" = f at *
  obtain ⟨⟨h1, h2⟩, -, -, b0, f0, c0, d0, -⟩ := hcs
  have h3 : c ^ 2 + -d ^ 2 ≠ 0 := fun h => by
    have : c ^ 2 = d ^ 2 := by linear_combination h
    rw [this] at h2; exact lt_irrefl _ h2
  have hcd : c + d ≠ 0 := fun h => h3 (by linear_combination (c - d) * h)
  have hcd' : c + -d ≠ 0 := fun h => h3 (by linear_combination (c + d) * h)
  have hs : ∀ᶠ v in 𝓝 t, Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s h1
    exact right_ne_zero_of_mul (Complex.slitPlane_ne_zero (((sine_varies (e := e') f0 s).const_mul b0).slit
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2)))
  have hk := cosecant_varies f0 hs
  simp only [rule76, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨hs.mono fun v hv => by
      simp [DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex, hv, hb, hc, hd, he', hf, hcd, hcd', d0], .inl ?_⟩
  · refine ((hk.const_mul (c := 1) (one_ne_zero)).const_add (1)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; try ring
  · refine ((hk.const_mul (c := -1) (neg_ne_zero.2 one_ne_zero)).const_add (1)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; try ring
  · refine ((hk.const_mul (c := -(c * (c + d)⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero hcd)))).const_add (c * (c + d)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := c * (c + -d)⁻¹) (mul_ne_zero c0 (inv_ne_zero hcd'))).const_add (c * (c + -d)⁻¹)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; ring
  · refine ((hk.const_mul (c := -(c * d⁻¹)) (neg_ne_zero.2 (mul_ne_zero c0 (inv_ne_zero d0)))).const_add (0)).congr fun v => ?_
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.1 #75, over ℂ for real `d`. -/
theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule76]) ellipticPi_supported_complex
    (fun E _ => rule76_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule76, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨h1, h2⟩, h, ⟨h5, h6⟩, b0, f0, c0, d0, h7, h8⟩ := hcs
  obtain ⟨C, rfl⟩ := real_of_sq_pos h5 h6
  obtain ⟨D, rfl⟩ := real_of_sq_pos h7 h8
  have hCD : D ^ 2 < C ^ 2 := by
    have : ((D : ℂ) ^ 2).re < ((C : ℂ) ^ 2).re := h2
    exact_mod_cast this
  have C0 : C ≠ 0 := by exact_mod_cast c0
  obtain ⟨r, r0, hr'⟩ := exists_pos_of_lt (u := (C + D : ℂ) * b⁻¹)
    (by simpa [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] using h.2.1)
    (by have := h.2.2
        simp [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] at this ⊢; linarith)
  obtain ⟨r1, r2, r3⟩ := rule76_factor r0 C0 hCD
  have h3 : (C : ℂ) ^ 2 + -(D : ℂ) ^ 2 ≠ 0 := by
    have : C ^ 2 + -D ^ 2 ≠ 0 := by linarith [hCD] |> fun h : 0 < C ^ 2 + -D ^ 2 => h.ne'
    exact_mod_cast this
  have hcd : (C + D : ℂ) ≠ 0 := fun h => h3 (by linear_combination (C - D : ℂ) * h)
  have hcd' : (C + -D : ℂ) ≠ 0 := fun h => h3 (by linear_combination (C + D : ℂ) * h)
  have hcd'' : (C - D : ℂ) ≠ 0 := by simpa [sub_eq_add_neg] using hcd'
  have hr : (C + D : ℂ) * b⁻¹ ∈ Complex.slitPlane := hr' ▸ ofReal_slit r0
  have hb : b = (((C + D) / r : ℝ) : ℂ) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
    push_cast; rw [← hr']; field_simp
  have hs := hF.1.eventually_nhds.mono fun s h1 => (((sine_varies (e := e) f0 s).const_mul b0).slit
      (.of_forall fun v => by fun_prop) (h1.mono fun v hv => hv.imp_right mul_eq_zero.2))
  have S := hs.and ((hF.2.1.and hF.2.2).mono fun v hv =>
    slit_of_sqrt_ne hv.1 (K.ne_of_closed_neg_one hv.2)) |>.and
      ((hC.1.and hC.2.1).and (hC.2.2.1.and (hC.2.2.2.1.and hC.2.2.2.2)))
  have qr := complexSqrt_ne_zero hr
  obtain ⟨g1, g2, g3, g4⟩ := rule77_core (e := e) (t := t) b0 c0 d0 f0 hcd hcd' hr
    (S.mono fun v hv => ⟨hv.1.1, hv.1.2, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩)
  have k1 : (0 : ℝ) < (C + D) / r * (C + D) := by
    have : C + D ≠ 0 := by exact_mod_cast hcd
    rw [show (C + D) / r * (C + D) = (C + D) ^ 2 / r by ring]; positivity
  have k2 : 0 < C ^ 2 - D ^ 2 := by linarith
  have e1 : b * (C + D : ℂ) = (((C + D) / r * (C + D) : ℝ) : ℂ) := by rw [hb]; push_cast; ring
  have e2 : (C : ℂ) ^ 2 + -(D : ℂ) ^ 2 = ((C ^ 2 - D ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have k3 : (C : ℂ) * FnC.sqrt (b * (C + D)) * (FnC.sqrt ((C : ℂ) ^ 2 + -(D : ℂ) ^ 2))⁻¹ =
      b * FnC.sqrt ((C + D : ℂ) * b⁻¹) * (FnC.sqrt ((C / (C + D) : ℝ) : ℂ) *
        FnC.sqrt ((C / (C - D) : ℝ) : ℂ)) := by
    rw [e1, e2, hr', complexSqrt_ofReal k1.le, complexSqrt_ofReal k2.le, complexSqrt_ofReal r0.le,
      complexSqrt_ofReal r1.le, complexSqrt_ofReal r2.le, hb]
    exact_mod_cast r3
  have q1 : (b * (C + D : ℂ)) ∈ Complex.slitPlane := e1 ▸ ofReal_slit k1
  have q2 : (C : ℂ) ^ 2 + -(D : ℂ) ^ 2 ∈ Complex.slitPlane := e2 ▸ ofReal_slit k2
  have q3 := complexSqrt_ne_zero q2
  refine ⟨?_, g4.congr_of_eventuallyEq (S.mono fun v hv => ?_)⟩
  · repeat' apply And.intro
    all_goals first
      | exact g3
      | exact g2
      | exact .inl hr
      | exact .inl q1
      | exact .inl q2
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact S.mono fun v hv => .inl hv.1.1
      | exact S.mono fun v hv => .inl hv.1.2
      | exact g1.mono fun v hv => hv.1
      | exact g1.mono fun v hv => hv.2
      | (simp [hcd, hcd', b0, d0, f0, qr, q3]; done)
      | exact S.mono fun v hv => .inl (complexSqrt_ne_zero hv.1.1)
  · have l1 := (slit_scale r2 (u := 1 + FnC.csc (e + f * v))
      (v := C * (1 + FnC.csc (e + f * v)) * (C + -D : ℂ)⁻¹) (by push_cast; field_simp [hcd'']; try ring)
      hv.2.2.2.1).2
    have l2 := (slit_scale r1 (u := 1 + -FnC.csc (e + f * v))
      (v := C * (1 + -FnC.csc (e + f * v)) * (C + D : ℂ)⁻¹) (by push_cast; field_simp)
      hv.2.2.1).2
    dsimp only
    rw [l1, l2]
    linear_combination (2 * Complex.tan (e + f * v) * FnC.sqrt (1 + FnC.csc (e + f * v)) *
      FnC.sqrt (1 + -FnC.csc (e + f * v)) * (f⁻¹ * (D : ℂ)⁻¹) *
      Heads.complexEllipticPi ((C + D : ℂ) * (D : ℂ)⁻¹)
          (FnC.arcsin (FnC.sqrt (C + D * Complex.sin (e + f * v)) *
            (FnC.sqrt (b * Complex.sin (e + f * v)))⁻¹ * (FnC.sqrt ((C + D : ℂ) * b⁻¹))⁻¹))
          ((-D + -C : ℂ) * (C + -D : ℂ)⁻¹)) * k3

theorem rule81_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule81.conditions rule81.body rule81.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule81, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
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
  have hk := sine_varies (e := e') f0
  have hA : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e' + f * v) ≠ 0 := by
    filter_upwards [hF.1.eventually_nhds] with s hs
    exact Complex.slitPlane_ne_zero ((((hk s).const_mul b0).const_add a).slit
      (.of_forall fun v => by fun_prop) hs)
  simp only [rule81, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    refine ⟨hA.mono fun v hv => by
      simp [DefinedF, evalF, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf, hv, hcd, hcd', n0], .inl ?_⟩
  · refine (((hk t).ratio (α := 1) (β := -1) (γ := a) (δ := b) (fun h => hab (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero hcd)))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine (((hk t).ratio (α := 1) (β := 1) (γ := a) (δ := b) (fun h => hab' (by linear_combination h))
      hA).const_mul (mul_ne_zero hdet (inv_ne_zero hcd'))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring
  · refine (((hk t).ratio (α := 1) (β := 0) (γ := a) (δ := b) (fun h => b0 (by linear_combination -h))
      hA).const_mul (mul_ne_zero hdet (neg_ne_zero.2 (inv_ne_zero n0)))).congr fun v => ?_
    simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd, he', hf]; ring

/-- RUBI 4.1.2.1 #78, over ℂ. -/
theorem rule81_v2fractional_complex : CRule.HoldsFX rule81.heads rule81 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule81]) ellipticPi_supported_complex
    (fun E _ => rule81_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule81, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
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
    obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := (a + b) * (c + d)⁻¹)
      (by simpa [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] using h.1.2.1)
      (by simpa [div_eq_mul_inv, Complex.inv_re, Complex.inv_im] using h.1.2.2)
    exact hr ▸ ofReal_slit r0
  have qr := complexSqrt_ne_zero hr
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have S : ∀ᶠ v in 𝓝 t, a + b * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧ Complex.cos (e + f * v) ≠ 0 := by
    filter_upwards [hF.1, hF.2.1, hF.2.2, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4 l5 l6
    have l3 := K.ne_of_closed_neg_one l3
    refine ⟨l1.resolve_right fun h0 => Complex.slitPlane_ne_zero l4 (by simp [h0]),
      slit_of_sqrt_ne l2 l3, fun h0 => ?_⟩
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
  have hN : ∀ v, a + b * Complex.sin (e + f * v) ≠ 0 → 1 - b * (c + d) * ((a + b)⁻¹ * d⁻¹) * ((a + b) *
      (c + d)⁻¹ * (c + d * Complex.sin (e + f * v)) * (a + b * Complex.sin (e + f * v))⁻¹) =
      (a * d + -(b * c)) * ((a + b * Complex.sin (e + f * v))⁻¹ * d⁻¹) := fun v hv => by
    field_simp; ring
  obtain ⟨p1, p2⟩ := twoRootsPi_complex (n := b * (c + d) * ((a + b)⁻¹ * d⁻¹)) (σ := 1)
    (c₁ := (2 * ((FnC.sqrt ((a + b) * (c + d)⁻¹))⁻¹ * (f⁻¹ * d⁻¹))))
    (g := fun v => (Complex.cos (e + f * v))⁻¹) rfl hab hab' hcd hcd' hdet
    (mul_ne_zero two_ne_zero (mul_ne_zero (inv_ne_zero qr) (mul_ne_zero (inv_ne_zero f0) (inv_ne_zero n0))))
    hk (DifferentiableAt.fun_inv (by fun_prop) S0.2.2) (inv_ne_zero S0.2.2) hw hW (by
      filter_upwards [S, hC.1, hC.2.1, hC.2.2] with v l1 l2 l3 l4
      refine ⟨Complex.slitPlane_ne_zero l1.2.1, ?_, l2, l3, ?_⟩
      · have := Complex.sin_sq_add_cos_sq (e + f * v)
        have hc := l1.2.2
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
    have hc := S0.2.2
    skip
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

end OSR.Rubi.S4_1_2_1
