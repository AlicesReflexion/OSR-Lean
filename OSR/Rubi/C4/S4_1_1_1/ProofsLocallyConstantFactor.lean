module

public import OSR.Rubi.C4.S4_1_1_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 4.1.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule25.conditions rule25.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule25.conditions F' rule25.result rule25.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule25] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : ((a + b) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * I.sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((a + (b * I.sin ((c + (d * x))))) * ((a + b))⁻¹) =
      ((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x))))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * I.sin ((c + (d * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * I.sin ((c + (d * x)))))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((a + (b * I.sin ((c + (d * x)))))) 2 *
      (I.root (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2)⁻¹ * I.root
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2 = I.root
      ((a + (b * I.sin ((c + (d * x)))))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := ratio_slope (u' := (b * (I.cos (c + (d * x)) * (d * 1))))
      (v' := ((b * (I.cos (c + (d * x)) * (d * 1))) * ((a + b))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (a + b) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination 1 * h5

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real := by
  refine ⟨by simp [Supported, rule25.heads], fun E _ => rule25_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule25] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (env "a" + env "b") := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule25] at h
      exact h)
  have u0 : (env "a" + (env "b" * (Interp.real.withExt E).sin ((env "c" + (env "d" * x))))) ≠ 0 :=
      by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    refine radicand_sin (E := E) (hF.mono fun v hv => ?_) (by grind) (by grind) (by grind)
    slope_values [rule25] at hv
    change (Interp.real.withExt E).rootDefined (_ + _ * (Interp.real.withExt E).sin _) 2
    grind
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (a + (b * (Interp.real.withExt E).sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * (Interp.real.withExt E).sin ((c + (d * x)))))) :=
      by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule25_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule25.conditions rule25.body rule25.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule25] at hc'
  simp only [rule25, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule25] at hv ⊢
      grind,
      (((varies_sin ((env "c")) (b := (env "d")) (by simp_all) t).const_mul
        (c := ((env "b") * (((env "a") + (env "b")))⁻¹)) (by
      slope_values [rule25] at hc
      grind)).const_add (((env "a") * (((env "a") + (env "b")))⁻¹))).congr fun v => by
      slope_values [rule25] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule25.heads]) rule25_cut (.inl rfl)
    fun E => rule25_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule25]))

theorem rule33_source_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr}
    (hB : Bases I P rule33_source.conditions rule33_source.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1))))
        (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule33_source.conditions F' rule33_source.result
      rule33_source.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule33_source] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : ((a + b) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * I.sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((a + (b * I.sin ((c + (d * x))))) * ((a + b))⁻¹) =
      ((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x))))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * I.sin ((c + (d * x))))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * I.sin ((c + (d * x)))))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2 *
      (I.root ((a + (b * I.sin ((c + (d * x)))))) 2)⁻¹ *
      (I.root (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * I.sin ((c + (d * x)))))) 2)⁻¹ =
      (I.root ((a + (b * I.sin ((c + (d * x)))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * (I.cos (c + (d * x)) * (d * 1))))
      (v' := ((b * (I.cos (c + (d * x)) * (d * 1))) * ((a + b))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (a + b) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (1) * h5

theorem rule33_source_v2fractional_real : CRule.HoldsFX rule33_source.heads rule33_source .real :=
    by
  refine ⟨by simp [Supported, rule33_source.heads], fun E _ => rule33_source_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule33_source] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (env "a" + env "b") := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule33_source] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "osrIntegral1" = osrIntegral1
      at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (b * (Interp.real.withExt E).sin ((c + (d * x))))) = ((a + b)) *
      (((a * ((a + b))⁻¹) + ((b * ((a + b))⁻¹) * (Interp.real.withExt E).sin ((c + (d * x)))))) :=
      by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * (Interp.real.withExt E).sin ((c + (d * x))))) ≠ 0 := L.of_root_ne (by grind)
      (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule33_source_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E)
    "x"
    rule33_source.conditions rule33_source.body rule33_source.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule33_source] at hc'
  simp only [rule33_source, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule33_source] at hv ⊢
      grind,
      (((varies_sin ((env "c")) (b := (env "d")) (by simp_all) t).const_mul
        (c := ((env "b") * (((env "a") + (env "b")))⁻¹)) (by
      slope_values [rule33_source] at hc
      grind)).const_add (((env "a") * (((env "a") + (env "b")))⁻¹))).congr fun v => by
      slope_values [rule33_source] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule33_source_v2fractional_complex : CRule.HoldsFX rule33_source.heads rule33_source
    .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule33_source.heads]) rule33_source_cut
      (.inl rfl)
    fun E => rule33_source_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [rule33_source]))

end OSR.Rubi.S4_1_1_1
