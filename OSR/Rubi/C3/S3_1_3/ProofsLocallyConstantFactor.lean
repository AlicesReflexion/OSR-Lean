module

public import OSR.Rubi.C3.S3_1_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 3.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S3_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule17_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule17.conditions rule17.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule17.conditions F' rule17.result rule17.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule17] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + ((e * (d)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d + (e * (x) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((1 + ((e * (d)⁻¹) * (x) ^ 2))) 2 * (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((e * (d)⁻¹) * (x) ^ 2))) 2)⁻¹ = (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (e * (2 * x ^ 1 * 1))) (v' := ((e * (d)⁻¹) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination ((a + (b * I.ln ((c * P.pow (x) (n)))))) * h5

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real := by
  refine ⟨by simp [Supported, rule17.heads], fun E _ => rule17_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule17] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule17] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + ((e * (d)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule17_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule17.conditions rule17.body rule17.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule17] at hc'
  simp only [rule17, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule17] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((env "e") * ((env "d"))⁻¹)) (by
      slope_values [rule17] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule17] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule17.heads]) rule17_cut (.inl rfl)
    fun E => rule17_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule17]))

end OSR.Rubi.S3_1_3
