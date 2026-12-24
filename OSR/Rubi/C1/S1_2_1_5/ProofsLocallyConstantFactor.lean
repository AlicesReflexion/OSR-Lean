module

public import OSR.Rubi.C1.S1_2_1_5.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.5: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule5.conditions rule5.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule5.conditions F' rule5.result rule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((g + (h * x))) (m)) * (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      h5

theorem rule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule5.conditions rule5.body rule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule5] at hc'
  simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule5] at hv ⊢,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rule5]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule5.heads]) rule5_cut (.inl rfl)
    fun E => rule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule5]))

theorem rule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule6.conditions rule6.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule6.conditions F' rule6.result rule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule6] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" =
      h, env "m" = m, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((g + (h * x))) (m)) * (P.pow ((d + (f * (x) ^ 2))) (q)) * h5

theorem rule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6.conditions rule6.body rule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule6] at hc'
  simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule6] at hv ⊢,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [rule6]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6.heads]) rule6_cut (.inl rfl)
    fun E => rule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6]))

theorem rule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule2.conditions rule2.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule2.conditions F' rule2.result rule2.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule2] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (a * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : a ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have c0 : a ≠ 0 := by simp_all
  have c1 : d ≠ 0 := by simp_all
  have e1 : (d) * ((a + (b * x)) + (c * (x) ^ 2)) = (a) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (rw [e0]; field_simp)
  obtain ⟨d1, d2, d3, d4, d5, h5⟩ := L.ratio_over (K := K) hj h1 hz0 c0 c1 e1
  have l := ratio_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((g + (h * x))) (I.ext.fn "m" [x])) *
      (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * h5

theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real := by
  refine ⟨by simp [Supported, rule2.heads], fun E _ => rule2_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule2] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
    exact q3.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule2] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule2_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule2.conditions rule2.body rule2.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule2] at hc'
  simp only [rule2, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule2] at hv ⊢
      try grind,
      (varies_trinomial ((env "d")) (b := (env "e")) (c := (env "f")) (by
      slope_values [rule2] at hc
      grind) t).congr fun v => by
      slope_values [rule2] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule2.heads]) rule2_cut (.inl rfl)
    fun E => rule2_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule2]))

theorem rule22_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule22.conditions rule22.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule22.conditions F' rule22.result rule22.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule22] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" = h at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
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
      | linear_combination ((g + (h * x))) * ((d + (f * (x) ^ 2)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) ((g + (h * x))) * ((d + (f * (x) ^ 2)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination ((g + (h * x))) * ((d + (f * (x) ^ 2)))⁻¹ * h5)

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real := by
  refine ⟨by simp [Supported, rule22.heads], fun E _ => rule22_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule22] at hc hx ⊢
  have hk : (∃ j : ℤ, ((1 * (3)⁻¹) : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [rule22] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" = h at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have nq := not_integer (x := ((1 * (3)⁻¹) : ℝ)) 1 3 (by decide) (by norm_num)
  exact defined_of_mul_or (by grind) hk e0

theorem rule22_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule22.conditions rule22.body rule22.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule22] at hc'
  simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule22] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rule22] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule22] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22.heads]) rule22_cut (.inl rfl)
    fun E => rule22_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule22]))

end OSR.Rubi.S1_2_1_5
