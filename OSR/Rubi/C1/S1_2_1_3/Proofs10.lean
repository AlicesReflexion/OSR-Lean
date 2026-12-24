module

public import OSR.Rubi.C1.S1_2_1_3.Stated3
public import OSR.Toolkit.EllipticPiLinear
public import OSR.Toolkit.MathlibImports
@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md)

The rule with a result in `EllipticPi`, over ℂ off the cuts of the result. -/

namespace OSR.Rubi.S1_2_1_3
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule99_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule99.conditions rule99.body rule99.offCutComplex := by
  refine cutThin_near fun env hcs t => ?_
  have K := PowerCalc.complexWith E
  simp [rule99, CondF, DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex,
    intValue?_two_complex] at hcs
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd' : env "d" = d, he' : env "e" = e, hf : env "f" = f, hg : env "g" = g at *
  generalize hsq : FnC.sqrt (b ^ 2 + -(4 * a * c)) = s at *
  have hs2 : s ^ 2 = b ^ 2 + -(4 * a * c) := by rw [← hsq]; simp [FnC.sqrt]
  obtain ⟨e0, g0, -, c0, hs, ⟨-, R0⟩, ⟨⟨-, u1⟩, u2⟩, ⟨⟨-, u3⟩, u4⟩, ⟨-, T0⟩, D0⟩ := hcs
  have T1 : b * f + s * f + -(2 * a * g) ≠ 0 := fun h => T0 (by linear_combination h)
  have P0 := Complex.slitPlane_ne_zero (slit_of_sqrt_ne u3 u4)
  have Q0 := Complex.slitPlane_ne_zero (slit_of_sqrt_ne u1 u2)
  have hl : ∀ᶠ u in 𝓝[≠] t, d + e * u ≠ 0 := by
    have : Differentiable ℂ fun v : ℂ => d + e * v := by fun_prop
    by_cases h0 : d + e * t = 0
    · filter_upwards [self_mem_nhdsWithin] with u hu h1
      exact hu (mul_left_cancel₀ e0 (by linear_combination h1 - h0))
    · exact (this.continuous.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl] with u hu w hw
  have hu' : ∀ᶠ v in 𝓝 u, d + e * v ≠ 0 :=
    (show Continuous fun v : ℂ => d + e * v by fun_prop).continuousAt.eventually_ne hu
  simp only [rule99, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> refine ⟨hu'.mono fun v hv => ?_, ?_⟩
  any_goals
    simp [DefinedF, evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, intValue?_two_complex,
      ha, hb, hc, hd', he', hf, hg, hsq, hs, T0, T1, Q0, g0, hv]
    done
  · refine .inl ((linear_varies (α := b + -s) (β := 2 * c) (mul_ne_zero two_ne_zero c0)).congr fun v => ?_)
    simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
  · refine (linears_mixed (A := (e * f + -(d * g)) * (b + s) * (2 * c * f + -(g * (b + s)))⁻¹)
      (B := (e * f + -(d * g)) * (2 * c) * (2 * c * f + -(g * (b + s)))⁻¹) rfl (fun h0 => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · refine absurd ?_ (mul_ne_zero (mul_ne_zero D0 P0) (inv_ne_zero Q0))
      linear_combination h0
    · simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
  · refine (linears_mixed (A := (e * f + -(d * g)) * (2 * a) * (b * f + s * f + -(2 * a * g))⁻¹)
      (B := (e * f + -(d * g)) * (b + s) * (b * f + s * f + -(2 * a * g))⁻¹) rfl (fun h0 => .of_forall fun v => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · have h1 : (b + s) * d + -(2 * a * e) = 0 := by
        refine (mul_eq_zero.1 (?_ : ((e * f + -(d * g)) * (b * f + s * f + -(2 * a * g))⁻¹) * ((b + s) * d + -(2 * a * e)) = 0)).resolve_left
          (mul_ne_zero D0 (inv_ne_zero T1))
        linear_combination h0
      linear_combination -(f + g * v) * (b * f + s * f + -(2 * a * g))⁻¹ * h1 + (d + e * v) * mul_inv_cancel₀ T1
    · simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
  · refine (linears_mixed (A := -(e * f + -(d * g)) * g⁻¹) (B := 0) rfl (fun h0 => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · refine absurd ?_ (mul_ne_zero (mul_ne_zero D0 e0) (inv_ne_zero g0))
      linear_combination h0
    · simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalF, K.pow_two, K.pow_neg_one, Interp.withExt, Interp.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring

/-- RUBI 1.2.1.3 #161, over ℂ. -/
theorem rule99_v2fractional_complex : CRule.HoldsFX rule99.heads rule99 .complex := by
  refine holdsFX_offCut_plain rfl rfl (by simp [rule99]) ellipticPi_supported_complex
    (fun E _ => rule99_thin E) fun E hE env hcs t hF hC => ?_
  have K := PowerCalc.complexWith E
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rule99, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, hv, hd, K.pow_two, K.pow_neg_one,
    Interp.withExt, Interp.complex, intValue?_two_complex, intValue?_neg_one_complex] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  have hs2 : FnC.sqrt (b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := by simp [FnC.sqrt]
  generalize FnC.sqrt (b ^ 2 + -(4 * a * c)) = s at *
  have sq : ∀ u : ℂ, FnC.sqrt u ^ 2 = u := fun u => by simp [FnC.sqrt]
  obtain ⟨e0, g0, -, c0, hs, ⟨-, R0⟩, ⟨⟨-, u1⟩, u2⟩, ⟨⟨-, u3⟩, u4⟩, ⟨-, T0⟩, D0⟩ := hcs
  have hQ := slit_of_sqrt_ne u1 u2
  have hP := slit_of_sqrt_ne u3 u4
  have P0 := Complex.slitPlane_ne_zero hP
  have Q0 := Complex.slitPlane_ne_zero hQ
  have T1 : b * f + s * f + -(2 * a * g) ≠ 0 := fun h => T0 (by linear_combination h)
  have lin : ∀ α β : ℂ, β ≠ 0 → (∀ᶠ v in 𝓝 t, α + β * v ∈ Complex.slitPlane ∨ α + β * v = 0) →
      ∀ᶠ v in 𝓝 t, α + β * v ∈ Complex.slitPlane := fun α β h0 h => h.eventually_nhds.mono fun s hs =>
    (linear_varies h0).slit (.of_forall fun v => by fun_prop) hs
  have hL := lin d e e0 hF.1
  have hf := lin f g g0 hF.2.1.1
  have hS : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.2, hF.2.2] with v l1 l2
    exact slit_of_sqrt_ne l1 (right_ne_zero_of_mul (K.ne_of_closed_neg_one (l2.imp_left fun h => mul_ne_zero h.1 h.2)))
  have half : ∀ᶠ v in 𝓝 t, 2 * a * c * (b + s)⁻¹ + c * v ∈ Complex.slitPlane ∧
      FnC.sqrt (b + -s + 2 * c * v) = FnC.sqrt 2 * FnC.sqrt (2 * a * c * (b + s)⁻¹ + c * v) := by
    filter_upwards [hC.1] with v l1
    have R0' : (b + s) ≠ 0 := R0
    simpa using slit_scale (r := 2) (u := 2 * a * c * (b + s)⁻¹ + c * v) two_pos (by
      push_cast; field_simp; linear_combination -hs2) l1
  have lin2 : ∀ᶠ v in 𝓝 t, -(e * f + -(d * g)) * (g * (d + e * v))⁻¹ ∈ Complex.slitPlane :=
    hC.2.2.2.mono fun v hv => by convert hv using 1; simp only [mul_inv]; ring
  have cut3 : ∀ᶠ v in 𝓝 t, (e * f + -(d * g)) * (2 * a + (b + s) * v) * ((d + e * v)⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹) ∈
      Complex.slitPlane :=
    hC.2.2.1.mono fun v hv => by first | exact hv | (convert hv using 1; ring)
  obtain ⟨g1, g2, g3⟩ := linearPi_complex (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g)
    (R := (b + s)) (S := fun v => a + b * v + c * v ^ 2) (n := e * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * g⁻¹))
    (m := (b * d + s * d + -(2 * a * e)) * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹))
    (M₁ := fun v => (e * f + -(d * g)) * ((b + s) + 2 * c * v) * ((d + e * v)⁻¹ * (2 * c * f + -(g * (b + s)))⁻¹))
    (M₂ := fun v => (e * f + -(d * g)) * (2 * a + (b + s) * v) * ((d + e * v)⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹))
    (by linear_combination -hs2) rfl rfl (by ring) rfl (fun v => by ring) c0 g0 P0 Q0 D0 T1 rfl (by ring)
    (fun v => rfl) (fun v => rfl) (by
      filter_upwards [hL, hf, hS, hC.2.1, cut3, lin2] with v l1 l2 l3 l4 l5 l6
      exact ⟨l1, l2, l3, l4, l5, l6⟩)
  refine ⟨?_, g3.congr_of_eventuallyEq (half.mono fun v hv => ?_)⟩
  · have L0 : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0 := hL.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact hs
      | exact g1
      | exact g2
      | exact .inl hP
      | exact .inl hQ
      | exact .inl R0
      | exact hF.1
      | exact hF.2.1.1
      | exact hF.2.1.2
      | exact hC.1.mono fun v hv => .inl hv
      | exact hC.2.1.mono fun v hv => .inl hv
      | exact cut3.mono fun v hv => .inl hv
      | exact half.mono fun v hv => .inl hv.1
      | exact L0.mono fun v hv => .inl ⟨Q0, hv⟩
      | exact L0.mono fun v hv => .inl ⟨T1, hv⟩
      | exact .inl ⟨g0, P0⟩
      | exact .inl ⟨T1, P0⟩
      | exact hL.mono fun v hv => .inl ⟨u2, complexSqrt_ne_zero hv⟩
      | exact hS.and half |>.mono fun v hv => .inl ⟨⟨⟨g0, u4⟩, complexSqrt_ne_zero hv.2.1⟩, complexSqrt_ne_zero hv.1⟩
  · dsimp only
    rw [hv.2]
    have h2 := sq 2
    have h3 := complexSqrt_ne_zero hv.1
    generalize FnC.sqrt (2 * a * c * (b + s)⁻¹ + c * v) = y at *
    have h4 : FnC.sqrt 2 * (FnC.sqrt 2 * y) * y⁻¹ = 2 := by
      rw [show FnC.sqrt 2 * (FnC.sqrt 2 * y) * y⁻¹ = FnC.sqrt 2 ^ 2 * (y * y⁻¹) by ring, h2, mul_inv_cancel₀ h3, mul_one]
    rw [mul_inv]
    linear_combination (FnC.sqrt (2 * c * f + -(g * (b + s))) * (d + e * v) *
      FnC.sqrt ((e * f + -(d * g)) * ((b + s) + 2 * c * v) * ((d + e * v)⁻¹ * (2 * c * f + -(g * (b + s)))⁻¹)) *
      FnC.sqrt ((e * f + -(d * g)) * (2 * a + (b + s) * v) * ((d + e * v)⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹)) *
      ((FnC.sqrt (a + b * v + c * v ^ 2))⁻¹ * ((FnC.sqrt (2 * c * d + -(e * (b + s))))⁻¹ * g⁻¹)) *
      Heads.complexEllipticPi (e * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * g⁻¹))
        (FnC.arcsin (FnC.sqrt (2 * c * d + -(e * (b + s))) * FnC.sqrt (f + g * v) *
          ((FnC.sqrt (d + e * v))⁻¹ * (FnC.sqrt (2 * c * f + -(g * (b + s))))⁻¹)))
        ((b * d + s * d + -(2 * a * e)) * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹))) * h4

end OSR.Rubi.S1_2_1_3
