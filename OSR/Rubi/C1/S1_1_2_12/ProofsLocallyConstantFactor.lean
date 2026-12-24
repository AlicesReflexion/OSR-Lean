module

public import OSR.Rubi.C1.S1_1_2_12.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.12: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_12

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule9.conditions rule9.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.var "x"))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule9.conditions F' rule9.result rule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule9] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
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
  · rw [g0']; linear_combination (P.pow ((d + (e * x))) (m)) * (I.ext.fn "Pq" [x]) * h5

theorem rule9_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule9.conditions rule9.body rule9.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule9] at hc'
  simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rule9]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rule9]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule9.heads]) rule9_cut (.inl rfl)
    fun E => rule9_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule9]))

end OSR.Rubi.S1_1_2_12
