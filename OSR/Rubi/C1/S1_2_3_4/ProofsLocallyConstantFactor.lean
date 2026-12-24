module

public import OSR.Rubi.C1.S1_2_3_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule116_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule116.conditions rule116.body F'
      [((.app2 .add (.app2 .mul (.var "d1") (.var "d2"))
        (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.var "x") (.var "n")))),
        (.var "q"))]) :
    AntiderivRecHoldsF I P "x" rule116.conditions F' rule116.result rule116.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule116] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1, env
      "e2" = e2, env "f" = f, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [q] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : (n * (2)⁻¹) = non2 := q2.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (d1 + (e1 * P.pow (x) ((n * (2)⁻¹)))) q := by grind
  have h2 : P.powDefined (d2 + (e2 * P.pow (x) ((n * (2)⁻¹)))) q := by grind
  have e0 : ((d1 * d2) + ((e1 * e2) * P.pow (x) (n))) =
      (d1 + (e1 * P.pow (x) ((n * (2)⁻¹)))) * (d2 + (e2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (q + -1 * K) (u' := (e1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (e2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((e1 * e2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule116_v2fractional_real : CRule.HoldsFX rule116.heads rule116 .real := by
  refine ⟨by simp [Supported, rule116.heads], fun E _ => rule116_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule116] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1, env
      "e2" = e2, env "f" = f, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" =
      q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : (n * (2)⁻¹) = non2 := q2.symm
  have hx : (PowerExt.realWith E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExt.realWith E).powDefined (d1 + (e1 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) q := by grind
  have h2 : (PowerExt.realWith E).powDefined (d2 + (e2 * (PowerExt.realWith E).pow (x)
      ((n * (2)⁻¹)))) q := by grind
  have e0 : ((d1 * d2) + ((e1 * e2) * (PowerExt.realWith E).pow (x) (n))) =
      (d1 + (e1 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) *
        (d2 + (e2 * (PowerExt.realWith E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule116_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule116.conditions rule116.body rule116.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule116] at hc'
  simp only [rule116, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rule116] at hv ⊢
      have h1 : (PowerExt.complexWith E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (Laws.complexWith E).dom_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule116_v2fractional_complex : CRule.HoldsFX rule116.heads rule116 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule116.heads]) rule116_cut (.inl rfl)
    fun E => rule116_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule116]))

end OSR.Rubi.S1_2_3_4
