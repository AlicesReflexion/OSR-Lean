module

public import OSR.Rubi.C4.S4_1_7.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.1.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0
      (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 *
      (I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2)⁻¹ * I.root
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2 = I.root
      ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := ratio_slope (u' := (b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1))))) (v' := ((b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1)))) * (a)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination 1 * h5

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule10] at h
      exact h)
  have u0 : (env "a" + (env "b" * ((Interp.real.withExt E).sin ((env "e" + (env "f" * x)))) ^ 2)) ≠
      0 := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    refine radicand_sin_sq (E := E) (hF.mono fun v hv => ?_) (by grind) (by grind) (by grind)
      (by grind)
    slope_values [rule10] at hv
    change (Interp.real.withExt E).rootDefined (_ + _ * (Interp.real.withExt E).sin _ ^ 2) 2
    grind
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (a + (b * ((Interp.real.withExt E).sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * ((Interp.real.withExt E).sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule10] at hv ⊢
      try grind,
      (((varies_sin_sq ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rule10] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule10] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem rule15_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule15_source.conditions rule15_source.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule15_source.conditions F' rule15_source.result
      rule15_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule15_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0
      (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2 *
      (I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2)⁻¹ =
      (I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1))))) (v' := ((b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1)))) * (a)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (1) * h5

theorem rule15_source_v2fractional_real : CRule.HoldsFX rule15_source.heads rule15_source .real :=
    by
  refine ⟨by simp [Supported, rule15_source.heads], fun E _ => rule15_source_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule15_source] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule15_source] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (b * ((Interp.real.withExt E).sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * ((Interp.real.withExt E).sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * ((Interp.real.withExt E).sin ((e + (f * x)))) ^ 2)) ≠ 0 := L.of_root_ne
      (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule15_source_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E)
    "x"
    rule15_source.conditions rule15_source.body rule15_source.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule15_source] at hc'
  simp only [rule15_source, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule15_source] at hv ⊢
      try grind,
      (((varies_sin_sq ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rule15_source] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule15_source] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule15_source_v2fractional_complex : CRule.HoldsFX rule15_source.heads rule15_source
    .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule15_source.heads]) rule15_source_cut
      (.inl rfl)
    fun E => rule15_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [rule15_source]))

end OSR.Rubi.S4_1_7
