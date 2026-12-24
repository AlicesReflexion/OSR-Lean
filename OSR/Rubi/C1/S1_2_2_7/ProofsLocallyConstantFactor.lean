module

public import OSR.Rubi.C1.S1_2_2_7.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_2_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule5.conditions listRule5.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule5.conditions F' listRule5.result listRule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (1) *
      (((d + (e * (x) ^ 2))) * (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (v' := (e * (2 * x ^ 1 * 1))) (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "Px" [x]) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule5.conditions listRule5.body listRule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule5] at hc'
  simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule5]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule5]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule5.heads]) listRule5_cut (.inl rfl)
    fun E => listRule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule5]))

theorem listRule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule6.conditions listRule6.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule6.conditions F' listRule6.result listRule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule6] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 4)) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (a + (c * (x) ^ 4)) = (1) * (((d + (e * (x) ^ 2))) *
      (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := (c * (4 * x ^ 3 * 1))) (v' := (e * (2 * x ^ 1 * 1)))
      (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "Px" [x]) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule6.conditions listRule6.body listRule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule6] at hc'
  simp only [listRule6, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule6] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule6]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule6] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule6]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule6_v2fractional_complex : CRule.HoldsFX listRule6.heads listRule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule6.heads]) listRule6_cut (.inl rfl)
    fun E => listRule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule6]))

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule9.conditions rule9.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule9.conditions F' rule9.result rule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule9] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2 := by grind
  have u0n : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) ((2)⁻¹)
      (I.root (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) *
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) * ((A + (B * (x) ^ 2)))⁻¹
      + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ :=
      slope_of_product (k := 1) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rule9_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule9.conditions rule9.body rule9.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule9] at hc'
  simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [rule9]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [rule9]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule9.heads]) rule9_cut (.inl rfl)
    fun E => rule9_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule9]))

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))
      := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by grind
  have u0n : (a + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((a + (c * (x) ^ 4))) ((2)⁻¹) (I.root ((a + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((c * (4 * x ^ 3 * 1))) * ((a + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) *
      ((A + (B * (x) ^ 2)))⁻¹ + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ := slope_of_product (k := 1) u0n v00n v10n
      (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule10] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [rule10]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule10] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [rule10]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem listRule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule13.conditions listRule13.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" listRule13.conditions F' listRule13.result listRule13.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule13] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2 := by grind
  have u0n : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) ((2)⁻¹)
      (I.root (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) *
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) * ((A + (B * (x) ^ 2)))⁻¹
      + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ :=
      slope_of_product (k := 1) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule13_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule13.conditions listRule13.body listRule13.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule13] at hc'
  simp only [listRule13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule13] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [listRule13]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule13] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [listRule13]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule13_v2fractional_complex : CRule.HoldsFX listRule13.heads listRule13 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule13.heads]) listRule13_cut
      (.inl rfl)
    fun E => listRule13_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule13]))

theorem listRule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule14.conditions listRule14.body F'
      [((.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.var "x") (.int 2)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .add (.app2 .mul (.var "a")
        (.pow (.var "A") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c")
        (.pow (.var "x") (.int 2))) (.pow (.var "B") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" listRule14.conditions F' listRule14.result listRule14.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule14] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((A + (B * (x) ^ 2))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((A + (B * (x) ^ 2))) ((2)⁻¹) (I.root ((A + (B * (x) ^ 2))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) ((2)⁻¹)
      (I.root (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹))) 2) := ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have g_A : A ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_B : B ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (c * (x) ^ 4)) = ((A + (B * (x) ^ 2))) * (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))
      := by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x ^ 2) * ((A * B))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by grind
  have u0n : (a + (c * (x) ^ 4)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((a + (c * (x) ^ 4))) ((2)⁻¹) (I.root ((a + (c * (x) ^ 4))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : ((c * (4 * x ^ 3 * 1))) * ((a + (c * (x) ^ 4)))⁻¹ = ((B * (2 * x ^ 1 * 1))) *
      ((A + (B * (x) ^ 2)))⁻¹ + (((c * (2 * x ^ 1 * 1)) * (B)⁻¹)) *
      (((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)))⁻¹ := slope_of_product (k := 1) u0n v00n v10n
      (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) (((-1) * 2 * x) * ((A * B))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (A + (B * (x) ^ 2)) = v0b at *
    generalize ((a * (A)⁻¹) + ((c * (x) ^ 2) * (B)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule14_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule14.conditions listRule14.body listRule14.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule14] at hc'
  simp only [listRule14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule14] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "B")) (by grind)).const_add ((env "A"))).congr fun v =>
        by
      slope_values [listRule14]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule14] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c") * ((env "B"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "A"))⁻¹))).congr fun v => by
      slope_values [listRule14]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule14_v2fractional_complex : CRule.HoldsFX listRule14.heads listRule14 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule14.heads]) listRule14_cut
      (.inl rfl)
    fun E => listRule14_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule14]))

end OSR.Rubi.S1_2_2_7
