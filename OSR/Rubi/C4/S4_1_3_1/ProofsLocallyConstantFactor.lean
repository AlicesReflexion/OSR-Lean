module

public import OSR.Rubi.C4.S4_1_3_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.1.3.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule32_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule32.conditions rule32.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "d")) (.app1 .sin (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule32.conditions F' rule32.result rule32.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule32] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : B = A := q1.symm
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * I.sin ((e + (f * x))))) = ((-1)) *
      ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * I.sin ((e + (f * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * I.sin ((e + (f * x)))))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) 2 *
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ *
      (I.root ((((-1) * c) + (((-1) * d) * I.sin ((e + (f * x)))))) 2)⁻¹ =
      (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * d) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination ((B + (B * I.sin ((e + (f * x)))))) *
        (P.pow ((a + (b * I.sin ((e + (f * x)))))) ((3 * (2)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) ((B + (B * I.sin ((e + (f * x)))))) *
        (P.pow ((a + (b * I.sin ((e + (f * x)))))) ((3 * (2)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination ((B + (B * I.sin ((e + (f * x)))))) *
        (P.pow ((a + (b * I.sin ((e + (f * x)))))) ((3 * (2)⁻¹)))⁻¹ * h5)

theorem rule32_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule32.conditions rule32.body rule32.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule32] at hc'
  simp only [rule32, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule32] at hv ⊢
      try grind,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "d"))) (by
      slope_values [rule32] at hc
      grind)).const_add (((-1) * (env "c")))).congr fun v => by
      slope_values [rule32] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule32.heads]) rule32_cut (.inl rfl)
    fun E => rule32_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule32]))

theorem rule30_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule30.conditions rule30.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule30.conditions F' rule30.result rule30.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule30] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f at *
  obtain ⟨q1, q2, q3⟩ := hc
  obtain rfl : B = A := q1.symm
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * I.sin ((e + (f * x)))) = ((-1)) * ((((-1) * b) * I.sin ((e + (f * x))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have nq := not_integer (x := ((3 * (2)⁻¹) : 𝕜)) 3 2 (by decide) (by norm_num)
  have h1 : P.powDefined (b * I.sin ((e + (f * x)))) (3 * (2)⁻¹) := by grind
  have ru := L.root_of_half _ _ 2 h1 (by push_cast; norm_num)
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  obtain ⟨-, -, a1⟩ := L.pow_half_over (m := (3 * (2)⁻¹)) (j := 1) (by push_cast; norm_num) h1
  obtain ⟨-, -, a2⟩ := L.pow_half_over (m := (3 * (2)⁻¹)) (j := 1) (by push_cast; norm_num)
      (L.root_pow _ (3 * (2)⁻¹) rv v0)
  have d3 := L.root_pow _ (3 * (2)⁻¹) rv v0
  have d4 := L.alg.ne_zero _ _ d3
  have h5 : (-1) * I.root ((((-1) * b) * I.sin ((e + (f * x))))) 2 *
      (I.root ((b * I.sin ((e + (f * x))))) 2)⁻¹ * (P.pow ((((-1) * b) * I.sin ((e + (f * x)))))
      (3 * (2)⁻¹))⁻¹ = (P.pow ((b * I.sin ((e + (f * x))))) (3 * (2)⁻¹))⁻¹ := by
    rw [a1, a2, zpow_one, zpow_one]
    generalize I.root ((((-1) * b) * I.sin ((e + (f * x))))) 2 = r at rv0 ⊢
    generalize I.root ((b * I.sin ((e + (f * x))))) 2 = s at ru0 ⊢
    rw [e0]
    generalize ((((-1) * b) * I.sin ((e + (f * x))))) = v at v0 ⊢
    field_simp
  have l := ratio_slope (u' := (b * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (((-1) * b) * (I.cos (e + (f * x)) * (f * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination ((B + (B * I.sin ((e + (f * x)))))) *
        (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) ((B + (B * I.sin ((e + (f * x)))))) *
        (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination ((B + (B * I.sin ((e + (f * x)))))) *
        (I.root ((c + (d * I.sin ((e + (f * x)))))) 2)⁻¹ * h5)

theorem rule30_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30.conditions rule30.body rule30.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule30] at hc'
  simp only [rule30, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule30] at hv ⊢
      try grind,
      (((varies_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := ((-1) * (env "b"))) (by
      slope_values [rule30] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rule30] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30.heads]) rule30_cut (.inl rfl)
    fun E => rule30_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule30]))

end OSR.Rubi.S4_1_3_1
