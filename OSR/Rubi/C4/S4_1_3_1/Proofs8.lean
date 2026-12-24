module

public import OSR.Rubi.C4.S4_1_3_1.Proofs6
public import OSR.Rubi.C4.S4_1_3_1.Stated4
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md)

A result in `EllipticPi`, over ℂ. -/

namespace OSR.Rubi.S4_1_3_1
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- RUBI 4.1.3.1 #39, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex := by
  refine ⟨ellipticPi_supported_complex, fun E hE env hcs t hF => ?_⟩
  have K := PowerCalc.complexWith E
  have R := EllipticRoot.complex E
  have T := SlitCalc.complex E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule39, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two,
    K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
    intValue?_neg_one_complex] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨⟨hb, hb'⟩, ⟨h1, h2⟩, rfl, A0, -, f0, a0, h3, h4⟩ := hcs
  obtain ⟨β, β0, rfl⟩ := exists_pos_of_lt hb hb'
  have lp : ∀ r : ℝ, 0 < r → (Interp.complex.withExt E).lt 0 (r : ℂ) := fun r h =>
    ⟨rfl, Complex.ofReal_im r, by simpa using h⟩
  obtain ⟨p1, p2⟩ := T.abs a β ⟨rfl, h3, by simpa using h4⟩ (lp β β0)
    ⟨rfl, by simpa [sub_eq_add_neg] using h1, by simpa using h2⟩
  have hW : a + (β : ℂ) ∈ Complex.slitPlane := (R.pos _ p1).1.2.resolve_right (R.pos _ p1).2
  have h : ∀ᶠ v in 𝓝 t, Complex.sin (e + f * v) ∈ Complex.slitPlane ∧
      a + β * Complex.sin (e + f * v) ∈ Complex.slitPlane := by
    filter_upwards [hF.1.1, hF.1.2, hF.2] with v g1 g2 g3
    have g3 := K.ne_of_closed_neg_one (g3.imp_left fun h => mul_ne_zero h.1 h.2)
    exact ⟨slit_of_sqrt_ne g1 (left_ne_zero_of_mul g3), slit_of_sqrt_ne g2 (right_ne_zero_of_mul g3)⟩
  have g := h.mono fun v hv => T.sine_data (I := Interp.complex.withExt E) (d := 1) (β := (β : ℂ))
    (a := a) (f := f) (e := e) (t := v)
    (EllipticCalc.complex E) R (PosCalc.complex E) (RootSub.complex E) (one_pow 2) (lp β β0) p1 p2
    ⟨⟨intValue?_two_complex, .inl (by simpa [Interp.withExt, Interp.complex] using hv.1)⟩,
      by simpa [Interp.withExt, Interp.complex] using Complex.slitPlane_ne_zero hv.1⟩
    ⟨⟨intValue?_two_complex, .inl (by simpa [Interp.withExt, Interp.complex] using hv.2)⟩,
      by simpa [Interp.withExt, Interp.complex] using Complex.slitPlane_ne_zero hv.2⟩
  simp only [RootOK, Interp.withExt, Interp.complex, one_mul, mul_one, intValue?_two_complex,
    true_and] at g
  have hw2 : ∀ v : ℂ, 1 + Complex.sin (e + f * v) ≠ 0 →
      1 - -1 * (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2 =
        2 * (1 + Complex.sin (e + f * v))⁻¹ := fun v hv => by
    have := Complex.sin_sq_add_cos_sq (e + f * v)
    field_simp
    linear_combination this
  have hi : ∀ u : ℂ, u ∈ Complex.slitPlane → u⁻¹ ∈ Complex.slitPlane := fun u hu =>
    have h0 := Complex.slitPlane_ne_zero hu
    (T.inv u ⟨⟨intValue?_two_complex, .inl hu⟩, h0⟩).1.1.2.resolve_right (inv_ne_zero h0)
  have hs : ∀ᶠ v in 𝓝 t,
      1 - (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2 ∈ Complex.slitPlane ∧
      1 - (β + -a) * (a + β)⁻¹ * (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2
        ∈ Complex.slitPlane ∧
      1 - -1 * (-(Complex.cos (e + f * v) * (1 + Complex.sin (e + f * v))⁻¹)) ^ 2
        ∈ Complex.slitPlane := by
    filter_upwards [g] with v hv
    refine ⟨?_, ?_, ?_⟩
    · rw [neg_sq]; exact hv.2.1.1.1.resolve_right hv.2.1.1.2
    · rw [neg_sq]; exact hv.2.2.1.1.1.resolve_right hv.2.2.1.1.2
    · have h0 := hv.1.1.resolve_right hv.1.2
      rw [hw2 v hv.1.2]
      refine (slit_scale (r := 2⁻¹) (by norm_num) ?_ (hi _ h0)).1
      push_cast; ring
  obtain ⟨p3, p4⟩ := arcsinPi_complex hs g.self_of_nhds.2.2.2.fun_neg
  have hsn := (hs.mono fun v hv => complexArcsin_neg (by simpa using hv.1))
  have k0 := complexSqrt_ne_zero hW
  refine ⟨⟨⟨.inl hW, .inl ⟨f0, k0⟩⟩, ⟨⟨g.mono fun v hv => .inl hv.1.2, hs.mono fun v hv => by
    simpa using hv.1⟩, .inl (Complex.slitPlane_ne_zero hW)⟩,
      (p3.and hsn).mono fun v hv => hv.2 ▸ hv.1⟩,
    ((p4.const_mul (4 * A * ((FnC.sqrt (a + β))⁻¹ * f⁻¹))).congr_deriv ?_).congr_of_eventuallyEq
      (hsn.mono fun v hv => by dsimp only; rw [hv])⟩
  obtain ⟨⟨-, q1⟩, ⟨-, q2⟩, ⟨-, q3⟩, -⟩ := g.self_of_nhds
  have q4 := hw2 t q1
  rw [q4, neg_sq, q2, q3]
  have h0 := h.self_of_nhds
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  have k1 := complexSqrt_ne_zero h0.1
  have k2 := complexSqrt_ne_zero h0.2
  have k3 : FnC.sqrt 2 ≠ 0 := fun h => two_ne_zero (α := ℂ) (by rw [← sq 2, h]; ring)
  have k4 : FnC.sqrt (1 + Complex.sin (e + f * t)) ≠ 0 := fun h => q1 (by
    rw [← sq (1 + Complex.sin (e + f * t)), h]; ring)
  have k5 := sq (1 + Complex.sin (e + f * t))
  have k6 := sq 2
  generalize FnC.sqrt (1 + Complex.sin (e + f * t)) = Z at *
  generalize FnC.sqrt (a + β * Complex.sin (e + f * t)) = Y at *
  generalize FnC.sqrt (a + β) = W at *
  generalize FnC.sqrt (Complex.sin (e + f * t)) = X at *
  generalize FnC.sqrt 2 = q at *
  field_simp
  rw [k6, k5]
  ring
end
end OSR.Rubi.S4_1_3_1
