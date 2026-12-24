module

public import OSR.Rubi.C1.S1_2_2_2.Stated2
public import OSR.Rubi.C1.S1_2_2_2.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule6.conditions listRule6.body listRule6.result
      listRule6.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule6] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.square_factor (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨2 * n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule6_v2fractional_real : CRule.HoldsFX listRule6.heads listRule6 .real :=
  ⟨by simp [Supported, listRule6.heads], fun E _ => listRule6_holdsF (Laws.realWith E)⟩

theorem listRule6_v2fractional_complex : CRule.HoldsFX listRule6.heads listRule6 .complex :=
  ⟨by simp [Supported, listRule6.heads], fun E _ => listRule6_holdsF (Laws.complexWith E)⟩

theorem listRule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule7.conditions listRule7.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule7.conditions F' listRule7.result listRule7.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule7] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (a) * ((1 + (((2 * c) * (x) ^ 2) * (b)⁻¹))) ^ 2
      := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_under (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope_under (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (((2 * c) * (2 * x ^ 1 * 1)) * (b)⁻¹)) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * h5

theorem listRule7_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule7.conditions listRule7.body listRule7.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule7] at hc'
  simp only [listRule7, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule7] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [listRule7]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule7_v2fractional_complex : CRule.HoldsFX listRule7.heads listRule7 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule7.heads]) listRule7_cut (.inl rfl)
    fun E => listRule7_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule7]))

end OSR.Rubi.S1_2_2_2
