module

public import OSR.Rubi.C1.S1_1_2_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : P.powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (b * (2 * x ^ 1 * 1))) (v' := (d * (2 * x ^ 1 * 1)))
    (z' := ((b * d) * (4 * x ^ 3 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExt.realWith E).powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [rule10])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

end OSR.Rubi.S1_1_2_4
