module

public import OSR.Rubi.C1.S1_1_2_7.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule51_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule51.conditions rule51.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule51.conditions F' rule51.result rule51.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule51] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = ((-1)) * ((((-1) * a) + (((-1) * b) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * (x) ^ 2)) (1 * (4)⁻¹) := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((1 * (4)⁻¹) : 𝕜)) 1 4 (by decide) (by norm_num); have pd :=
        @Laws.defined_of_or 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2))) ((1 * (4)⁻¹)) *
      (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ * (P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2)))
      ((1 * (4)⁻¹)))⁻¹ = (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := ratio_slope (u' := (b * (2 * x ^ 1 * 1))) (v' := (((-1) * b) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(1 * (4)⁻¹)) * l
  · first
      | linear_combination (1) * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((c + (d * x)))⁻¹ * h5)

theorem rule51_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule51.conditions rule51.body rule51.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule51] at hc'
  simp only [rule51, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule51] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rule51] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rule51] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule51.heads]) rule51_cut (.inl rfl)
    fun E => rule51_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule51]))

theorem rule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule54.conditions rule54.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule54.conditions F' rule54.result rule54.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule54] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (c * (x) ^ 2)) (1 * (3)⁻¹) := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((1 * (3)⁻¹) : 𝕜)) 1 3 (by decide) (by norm_num); have pd :=
        @Laws.defined_of_or 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹))) ((1 * (3)⁻¹)) *
      (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ * (P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹)))
      ((1 * (3)⁻¹)))⁻¹ = (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := ratio_slope (u' := (c * (2 * x ^ 1 * 1))) (v' := ((c * (2 * x ^ 1 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(1 * (3)⁻¹)) * l
  · first
      | linear_combination (1) * ((d + (e * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((d + (e * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((d + (e * x)))⁻¹ * h5)

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real := by
  refine ⟨by simp [Supported, rule54.heads], fun E _ => rule54_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule54] at hc hx ⊢
  have hk : (∃ j : ℤ, ((1 * (3)⁻¹) : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q2
      slope_values [rule54] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have nq := not_integer (x := ((1 * (3)⁻¹) : ℝ)) 1 3 (by decide) (by norm_num)
  exact defined_of_mul_or (by grind) hk e0

theorem rule54_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule54.conditions rule54.body rule54.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule54] at hc'
  simp only [rule54, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule54] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rule54] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule54] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54.heads]) rule54_cut (.inl rfl)
    fun E => rule54_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule54]))

end OSR.Rubi.S1_1_2_7
