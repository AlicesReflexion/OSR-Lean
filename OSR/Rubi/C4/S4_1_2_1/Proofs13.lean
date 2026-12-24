module

public import OSR.Rubi.C4.S4_1_2_1.Stated4
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md)

Results in `EllipticPi`, over ℂ, off the cuts of the result. -/

namespace OSR.Rubi.S4_1_2_1
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivative for #72; #73 is the same with `-b`, `-d`, and `e + π`. -/
theorem rule73_core {a b c d e f t : ℂ} {r : ℝ} (hr : 0 < r) (hcd : c + d = r) (hab : a + b ≠ 0)
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : b * c ≠ a * d)
    (hF : ∀ᶠ v in 𝓝 t, c + d * Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      (a + b * Complex.sin (e + f * v)) * (a + b)⁻¹ ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, Heads.ComplexEllipticPiDomain (2 * b * (a + b)⁻¹)
        (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) (2 * d * (c + d)⁻¹)) ∧
      HasDerivAt (fun v => Heads.complexEllipticPi (2 * b * (a + b)⁻¹)
          (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) (2 * d * (c + d)⁻¹))
        ((a + b) * FnC.sqrt (c + d) * ((a + b * Complex.sin (e + f * t)) *
          FnC.sqrt (c + d * Complex.sin (e + f * t)))⁻¹ * (2⁻¹ * f)) t := by
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : ∀ v, Complex.sin (e + f * v) =
      1 - 2 * Complex.sin (2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v)) ^ 2 := fun v => by
    have := (EllipticCalc.complex .none).sin_sub (e + f * v)
    simp only [Interp.withExt, Interp.complex] at this
    rw [this]; ring_nf
  have hm : ∀ v, c + d * Complex.sin (e + f * v) =
      r * ((c + d * Complex.sin (e + f * v)) * (c + d)⁻¹) := fun v => by rw [hcd]; field_simp
  rw [hcd] at hm ⊢
  obtain ⟨p1, p2⟩ := affinePi_complex (n := 2 * b * (a + b)⁻¹) (m := 2 * d * (r : ℂ)⁻¹)
    (e := 2⁻¹ * (e + -(Real.pi * 2⁻¹))) (f := 2⁻¹ * f) (t := t)
    (g := fun v => 2⁻¹ * (e + -(Real.pi * 2⁻¹) + f * v))
    (M := fun v => (c + d * Complex.sin (e + f * v)) * (r : ℂ)⁻¹)
    (N := fun v => (a + b * Complex.sin (e + f * v)) * (a + b)⁻¹)
    (fun h => h1 (by rw [← div_eq_mul_inv, div_eq_one_iff_eq hab] at h; linear_combination -h))
    (fun h => h2 (by
      rw [← div_eq_mul_inv, div_eq_one_iff_eq r0] at h; linear_combination hcd - h))
    (fun h => h3 (by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hab r0] at h
      linear_combination h / 2 + b * hcd))
    (fun v => by ring)
    (hF.mono fun v h => ⟨(slit_scale hr (hm v) h.1).1, h.2⟩)
    (fun v => by rw [hs v]; generalize Complex.sin _ = s; field_simp; linear_combination hcd)
    (fun v => by rw [hs v]; generalize Complex.sin _ = s; field_simp; ring)
  refine ⟨p1, p2.congr_deriv ?_⟩
  have h0 := hF.self_of_nhds
  have q1 := complexSqrt_ne_zero (ofReal_slit hr)
  have q2 := complexSqrt_ne_zero (slit_scale hr (hm t) h0.1).1
  have q3 : a + b * Complex.sin (e + f * t) ≠ 0 :=
    left_ne_zero_of_mul (Complex.slitPlane_ne_zero h0.2)
  conv_rhs => rw [(slit_scale hr (hm t) h0.1).2]
  field_simp

theorem rule73_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule73.conditions rule73.body rule73.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule73, CondF, DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex] at hcs
  obtain ⟨-, h1, -, -, b0, f0, -⟩ := hcs
  have hab : env "a" + env "b" ≠ 0 := fun h => h1 (by linear_combination (env "a" - env "b") * h)
  simp only [rule73, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF, hab, Interp.withExt, Interp.complex],
    .inl ((((sine_varies (e := env "e") f0 t).const_mul (mul_ne_zero (inv_ne_zero hab) b0)).const_add
      ((env "a" + env "b")⁻¹ * env "a")).congr fun v => by
        simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex]; ring)⟩

/-- RUBI 4.1.2.1 #72, over ℂ. -/
theorem rule73_v2fractional_complex : CRule.HoldsFX rule73.heads rule73 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule73]) ellipticPi_supported_complex
    (fun E _ => rule73_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule73, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, b0, f0, d0⟩ := hcs
  obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := c + d) (by simpa using h4) (by simpa using h5)
  have hab : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have hs : c + d ∈ Complex.slitPlane := hr ▸ ofReal_slit r0
  obtain ⟨p1, p2⟩ := rule73_core (e := e) (f := f) (t := t) r0 hr hab
    (fun h => h2 (by rw [h]; ring)) (fun h => h3 (by rw [h]; ring))
    (fun h => h1 (by linear_combination h)) (by
      filter_upwards [hF.1, hF.2, hC] with v l1 l2 l3
      exact ⟨slit_of_sqrt_ne l1 (right_ne_zero_of_mul
        (K.ne_of_closed_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2))), l3⟩)
  have q := complexSqrt_ne_zero hs
  refine ⟨⟨⟨.inl hs, .inl ⟨⟨f0, hab⟩, q⟩⟩, ⟨.inl hab, .inl (Complex.slitPlane_ne_zero hs)⟩, p1⟩,
    (p2.const_mul _).congr_deriv ?_⟩
  field_simp

theorem rule74_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule74.conditions rule74.body rule74.offCutComplex := by
  refine cutThin_mixed fun env hcs t hF e he => ?_
  have K := PowerCalc.complexWith E
  simp [rule74, CondF, DefinedF, evalF, K.pow_two, Interp.withExt, Interp.complex, intValue?_two_complex] at hcs
  obtain ⟨-, h1, -, -, b0, f0, -⟩ := hcs
  have hab : env "a" + -env "b" ≠ 0 := fun h => h1 (by linear_combination (env "a" + env "b") * h)
  simp only [rule74, List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact ⟨.of_forall fun v => by simp [DefinedF, evalF, hab, Interp.withExt, Interp.complex],
    .inl ((((sine_varies (e := env "e") f0 t).const_mul (mul_ne_zero (inv_ne_zero hab) b0)).const_add
      ((env "a" + -env "b")⁻¹ * env "a")).congr fun v => by
        simp [evalF, K.pow_neg_one, Interp.withExt, Interp.complex]; ring)⟩

/-- RUBI 4.1.2.1 #73, over ℂ. -/
theorem rule74_v2fractional_complex : CRule.HoldsFX rule74.heads rule74 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule74]) ellipticPi_supported_complex
    (fun E _ => rule74_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule74, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, h3, ⟨h4, h5⟩, b0, f0, d0⟩ := hcs
  obtain ⟨r, r0, hr⟩ := exists_pos_of_lt (u := c + -d) (by simpa using h4) (by simpa using h5)
  have hab : a + -b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have hs : c + -d ∈ Complex.slitPlane := hr ▸ ofReal_slit r0
  have hp : ∀ v, Complex.sin (e + Real.pi + f * v) = -Complex.sin (e + f * v) := fun v => by
    rw [show e + Real.pi + f * v = e + f * v + Real.pi by ring, Complex.sin_add_pi]
  obtain ⟨p1, p2⟩ := rule73_core (a := a) (b := -b) (c := c) (d := -d) (e := e + Real.pi) (f := f)
    (t := t) r0 hr hab
    (fun h => h2 (by rw [h]; ring)) (fun h => h3 (by rw [h]; ring))
    (fun h => h1 (by linear_combination -h)) (by
      filter_upwards [hF.1, hF.2, hC] with v l1 l2 l3
      rw [hp, neg_mul_neg, neg_mul_neg]
      exact ⟨slit_of_sqrt_ne l1 (right_ne_zero_of_mul
        (K.ne_of_closed_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2))), l3⟩)
  have q := complexSqrt_ne_zero hs
  have hg : ∀ v : ℂ, e + Real.pi + -(Real.pi * 2⁻¹) + f * v = e + Real.pi * 2⁻¹ + f * v := fun v => by
    ring
  simp only [hg, hp, mul_neg, neg_mul] at p1 p2
  refine ⟨⟨⟨.inl hs, .inl ⟨⟨f0, hab⟩, q⟩⟩, ⟨.inl hab, .inl (Complex.slitPlane_ne_zero hs)⟩, p1⟩,
    (p2.const_mul _).congr_deriv ?_⟩
  field_simp

end
end OSR.Rubi.S4_1_2_1
