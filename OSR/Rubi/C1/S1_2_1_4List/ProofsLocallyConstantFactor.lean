module

public import OSR.Rubi.C1.S1_2_1_4List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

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

end OSR.Rubi.S1_2_1_4List
