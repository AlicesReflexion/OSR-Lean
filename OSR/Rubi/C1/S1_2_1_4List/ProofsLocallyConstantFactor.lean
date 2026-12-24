module

public import OSR.Rubi.C1.S1_2_1_4List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.2.1.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_4List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule53_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule53.conditions listRule53.body F'
      [((.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul
        (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" listRule53.conditions F' listRule53.result listRule53.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule53] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : P.powDefined (d + (e * x)) m := by grind
  have h2 : P.powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (e * 1)) (v' := (g * 1))
    (z' := ((e * g) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem listRule53_v2fractional_real : CRule.HoldsFX listRule53.heads listRule53 .real := by
  refine ⟨by simp [Supported, listRule53.heads], fun E _ => listRule53_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule53] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : (PowerExt.realWith E).powDefined (d + (e * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem listRule53_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule53.conditions listRule53.body listRule53.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule53] at hc'
  simp only [listRule53, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [listRule53])

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule53_v2fractional_complex : CRule.HoldsFX listRule53.heads listRule53 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule53.heads]) listRule53_cut
      (.inl rfl)
    fun E => listRule53_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule53]))

theorem listRule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule54.conditions listRule54.body F'
      [((.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul
        (.app2 .mul (.var "e") (.var "g")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" listRule54.conditions F' listRule54.result listRule54.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule54] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : P.powDefined (d + (e * x)) m := by grind
  have h2 : P.powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (e * 1)) (v' := (g * 1))
    (z' := ((e * g) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem listRule54_v2fractional_real : CRule.HoldsFX listRule54.heads listRule54 .real := by
  refine ⟨by simp [Supported, listRule54.heads], fun E _ => listRule54_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule54] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := by linear_combination q1
  have h1 : (PowerExt.realWith E).powDefined (d + (e * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (f + (g * x)) m := by grind
  have e0 : ((d * f) + ((e * g) * (x) ^ 2)) =
      (d + (e * x)) * (f + (g * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem listRule54_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule54.conditions listRule54.body listRule54.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule54] at hc'
  simp only [listRule54, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [listRule54])

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule54_v2fractional_complex : CRule.HoldsFX listRule54.heads listRule54 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule54.heads]) listRule54_cut
      (.inl rfl)
    fun E => listRule54_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule54]))

theorem listRule67_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule67.conditions listRule67.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule67.conditions F' listRule67.result listRule67.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule67] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : p = m := by linear_combination -q1
  have h1 : P.powDefined (d + (e * x)) p := by grind
  have h2 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((a * d) + ((c * e) * (x) ^ 3)) =
      (d + (e * x)) * ((a + (b * x)) + (c * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (e * 1)) (v' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
    (z' := ((c * e) * (3 * x ^ 2 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem listRule67_v2fractional_real : CRule.HoldsFX listRule67.heads listRule67 .real := by
  refine ⟨by simp [Supported, listRule67.heads], fun E _ => listRule67_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule67] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : p = m := by linear_combination -q1
  have h1 : (PowerExt.realWith E).powDefined (d + (e * x)) p := by grind
  have h2 : (PowerExt.realWith E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((a * d) + ((c * e) * (x) ^ 3)) =
      (d + (e * x)) * ((a + (b * x)) + (c * (x) ^ 2)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem listRule67_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule67.conditions listRule67.body listRule67.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule67] at hc'
  simp only [listRule67, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [listRule67])

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule67_v2fractional_complex : CRule.HoldsFX listRule67.heads listRule67 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule67.heads]) listRule67_cut
      (.inl rfl)
    fun E => listRule67_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule67]))

theorem listRule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule2.conditions listRule2.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule2.conditions F' listRule2.result listRule2.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule2] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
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
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem listRule2_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule2.conditions listRule2.body listRule2.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule2] at hc'
  simp only [listRule2, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule2] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [listRule2]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule2.heads]) listRule2_cut (.inl rfl)
    fun E => listRule2_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule2]))

theorem listRule45_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule45.conditions listRule45.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule45.conditions F' listRule45.result listRule45.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule45] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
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
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (1) * (((d + (e * x))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem listRule45_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule45.conditions listRule45.body listRule45.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule45] at hc'
  simp only [listRule45, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule45] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule45]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule45] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule45]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule45_v2fractional_complex : CRule.HoldsFX listRule45.heads listRule45 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule45.heads]) listRule45_cut
      (.inl rfl)
    fun E => listRule45_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule45]))

theorem listRule46_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule46.conditions listRule46.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule46.conditions F' listRule46.result listRule46.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule46] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 2)) p := by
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
  have e0 : (a + (c * (x) ^ 2)) = (1) * (((d + (e * x))) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) :=
      by grind
  have h2 : P.powDefined (d + (e * x)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := (c * (2 * x ^ 1 * 1))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (P.pow ((f + (g * x))) (n)) * h5

theorem listRule46_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule46.conditions listRule46.body listRule46.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule46] at hc'
  simp only [listRule46, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule46] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule46]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule46] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule46]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule46_v2fractional_complex : CRule.HoldsFX listRule46.heads listRule46 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule46.heads]) listRule46_cut
      (.inl rfl)
    fun E => listRule46_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule46]))

theorem listRule43_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule43.conditions listRule43.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule43.conditions F' listRule43.result listRule43.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule43] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  have q1 := hc
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := slope_monomial u1n v00n x0 (by
    try simp only [w1]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [w1, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (p) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (m) = yv1 at *
    try generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule43_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule43.conditions listRule43.body listRule43.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule43] at hc'
  simp only [listRule43, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule43] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule43]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule43] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [listRule43]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule43_v2fractional_complex : CRule.HoldsFX listRule43.heads listRule43 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule43.heads]) listRule43_cut
      (.inl rfl)
    fun E => listRule43_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule43]))

theorem listRule107_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P listRule107.conditions listRule107.body F'
      [((.var "x"), (.var "n")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.int 0))]) :
    AntiderivRecHoldsF I P "x" listRule107.conditions F' listRule107.result listRule107.integrals :=
      by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule107] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * x) m := by grind
  have hg : P.powDefined (g * x) n := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have ew : d * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ + -1 * e * x * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ =
      (d + e * x)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * m = -m by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem listRule107_simpleZeros {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    :
    SimpleZeros I P listRule107.conditions listRule107.body listRule107.excluded := by
  intro env hc t hF e he
  slope_values [listRule107] at hc
  simp only [listRule107, List.mem_singleton] at he
  obtain rfl := he
  refine ⟨fun v => env "d" ^ 2 + -1 * env "e" ^ 2 * v ^ 2, _, .of_forall fun v => ⟨?_, ?_⟩,
    ((hasDerivAt_pow 2 t).const_mul _).const_add _, fun h0 h1 => ?_⟩
  · slope_values [listRule107]
  · slope_values [listRule107]
  · have d0 : env "d" ≠ 0 := by grind
    have e0 : env "e" ≠ 0 := by grind
    have t0 : t = 0 := by simpa [e0] using h1
    simp [t0, d0] at h0

theorem listRule107_v2fractional_real : CRule.HoldsFX listRule107.heads listRule107 .real := by
  refine ⟨by simp [Supported, listRule107.heads], fun E _ =>
      ⟨(listRule107_simpleZeros (Laws.realWith E)).isolated (Laws.realWith E),
    listRule107_holdsF (Laws.realWith E) (PowerIdentities.realWith E)
    (bases_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 2))))]
      _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule107] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "n" = j) ∨ 0 < env "g" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact q1.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [listRule107] at h
      exact h)
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [listRule107] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hg : (PowerExt.realWith E).powDefined (g * x) n := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  exact defined_of_mul_or hg x0 rfl

theorem listRule107_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E)
    "x"
    listRule107.conditions listRule107.body listRule107.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule107] at hc'
  simp only [listRule107, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule107] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule107]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule107_v2fractional_complex : CRule.HoldsFX listRule107.heads listRule107 .complex :=
  holdsFX_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule107.heads]) listRule107_cut 
    (fun E => listRule107_simpleZeros (Laws.complexWith E))
    fun E => listRule107_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [listRule107]))

end OSR.Rubi.S1_2_1_4List
