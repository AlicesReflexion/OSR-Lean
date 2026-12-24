module

public import OSR.Rubi.C1.S1_2_1_7List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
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
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, by linear_combination (p + -1 * K) * l, by linear_combination
      (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5⟩

theorem listRule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule6.conditions listRule6.body listRule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule6] at hc'
  simp only [listRule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule6] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule6]
      try ring⟩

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
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, by linear_combination (p + -1 * K) * l, by linear_combination
      (P.pow ((d + (f * (x) ^ 2))) (q)) * (((A + (B * x)) + (C * (x) ^ 2))) * h5⟩

theorem listRule7_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule7.conditions listRule7.body listRule7.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule7] at hc'
  simp only [listRule7, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule7] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule7]
      try ring⟩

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
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, by linear_combination (p + -1 * K) * l, by linear_combination
      (P.pow ((d + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5⟩

theorem listRule8_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule8.conditions listRule8.body listRule8.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule8] at hc'
  simp only [listRule8, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule8] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule8]
      try ring⟩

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
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, by linear_combination (p + -1 * K) * l, by linear_combination
      (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * (((A + (B * x)) + (C * (x) ^ 2))) * h5⟩

theorem listRule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule5.conditions listRule5.body listRule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule5] at hc'
  simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun
        v => by
      slope_values [listRule5]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule5.heads]) listRule5_cut (.inl rfl)
    fun E => listRule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule5]))

end OSR.Rubi.S1_2_1_7List
