module

public import OSR.Rubi.C1.S1_1_1_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule59_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule59.conditions rule59.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule59.conditions F' rule59.result rule59.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule59] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real := by
  refine ⟨by simp [Supported, rule59.heads], fun E _ => rule59_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule59] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : (PowerExt.realWith E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule59_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule59.conditions rule59.body rule59.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule59] at hc'
  simp only [rule59, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [rule59])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule59.heads]) rule59_cut (.inl rfl)
    fun E => rule59_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule59]))

theorem listRule51_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule51.conditions listRule51.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" listRule51.conditions F' listRule51.result listRule51.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule51] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem listRule51_v2fractional_real : CRule.HoldsFX listRule51.heads listRule51 .real := by
  refine ⟨by simp [Supported, listRule51.heads], fun E _ => listRule51_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule51] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : (PowerExt.realWith E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem listRule51_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule51.conditions listRule51.body listRule51.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule51] at hc'
  simp only [listRule51, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [listRule51])

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule51_v2fractional_complex : CRule.HoldsFX listRule51.heads listRule51 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule51.heads]) listRule51_cut
      (.inl rfl)
    fun E => listRule51_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule51]))

end OSR.Rubi.S1_1_1_3
