module

public import OSR.Rubi.C1.S1_2_1_7List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_7List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule6.conditions listRule6.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule6.conditions F' listRule6.result listRule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule6] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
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
  · linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5

theorem listRule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule6.conditions listRule6.body listRule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule6] at hc'
  simp only [listRule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule6] at hv ⊢,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule6]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule6_v2fractional_complex : CRule.HoldsFX listRule6.heads listRule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule6.heads]) listRule6_cut (.inl rfl)
    fun E => listRule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule6]))

theorem listRule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule7.conditions listRule7.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule7.conditions F' listRule7.result listRule7.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule7] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "f" = f, env "p" = p, env "q" = q at *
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
  · linear_combination (P.pow ((d + (f * (x) ^ 2))) (q)) * (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem listRule7_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule7.conditions listRule7.body listRule7.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule7] at hc'
  simp only [listRule7, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule7] at hv ⊢,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule7]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule7_v2fractional_complex : CRule.HoldsFX listRule7.heads listRule7 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule7.heads]) listRule7_cut (.inl rfl)
    fun E => listRule7_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule7]))

theorem listRule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule8.conditions listRule8.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule8.conditions F' listRule8.result listRule8.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule8] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" =
      f, env "p" = p, env "q" = q at *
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
  · linear_combination (P.pow ((d + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5

theorem listRule8_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule8.conditions listRule8.body listRule8.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule8] at hc'
  simp only [listRule8, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule8] at hv ⊢,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule8]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule8.heads]) listRule8_cut (.inl rfl)
    fun E => listRule8_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule8]))

theorem listRule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule5.conditions listRule5.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule5.conditions F' listRule5.result listRule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule5] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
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
  · linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem listRule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule5.conditions listRule5.body listRule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule5] at hc'
  simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule5]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule5.heads]) listRule5_cut (.inl rfl)
    fun E => listRule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule5]))

theorem listRule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule3.conditions listRule3.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule3.conditions F' listRule3.result listRule3.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule3] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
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
  · rw [g0']; linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem listRule3_v2fractional_real : CRule.HoldsFX listRule3.heads listRule3 .real := by
  refine ⟨by simp [Supported, listRule3.heads], fun E _ => listRule3_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule3] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
    exact q3.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [listRule3] at h
      exact h)
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem listRule3_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule3.conditions listRule3.body listRule3.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule3] at hc'
  simp only [listRule3, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule3] at hv ⊢
      try grind,
      (varies_trinomial ((env "d")) (b := (env "e")) (c := (env "f")) (by
      slope_values [listRule3] at hc
      grind) t).congr fun v => by
      slope_values [listRule3] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule3_v2fractional_complex : CRule.HoldsFX listRule3.heads listRule3 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule3.heads]) listRule3_cut (.inl rfl)
    fun E => listRule3_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule3]))

theorem listRule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule4.conditions listRule4.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule4.conditions F' listRule4.result listRule4.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule4] at hc hF hz ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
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
  · rw [g0']; linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      ((A + (C * (x) ^ 2))) * h5

theorem listRule4_v2fractional_real : CRule.HoldsFX listRule4.heads listRule4 .real := by
  refine ⟨by simp [Supported, listRule4.heads], fun E _ => listRule4_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule4] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
    exact q3.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [listRule4] at h
      exact h)
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem listRule4_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule4.conditions listRule4.body listRule4.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule4] at hc'
  simp only [listRule4, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule4] at hv ⊢
      try grind,
      (varies_trinomial ((env "d")) (b := (env "e")) (c := (env "f")) (by
      slope_values [listRule4] at hc
      grind) t).congr fun v => by
      slope_values [listRule4] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule4_v2fractional_complex : CRule.HoldsFX listRule4.heads listRule4 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule4.heads]) listRule4_cut (.inl rfl)
    fun E => listRule4_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule4]))

end OSR.Rubi.S1_2_1_7List
