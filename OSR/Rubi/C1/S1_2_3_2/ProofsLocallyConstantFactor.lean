module

public import OSR.Rubi.C1.S1_2_3_2.Stated2
public import OSR.Rubi.C1.S1_2_3_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.3.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule4.conditions listRule4.body listRule4.result
      listRule4.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule4] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨rfl, hc⟩ := hc
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : c * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      (((b * (2)⁻¹) + (c * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.square_factor (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨2 * n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule4_v2fractional_real : CRule.HoldsFX listRule4.heads listRule4 .real :=
  ⟨by simp [Supported, listRule4.heads], fun E _ => listRule4_holdsF (Laws.realWith E)⟩

theorem listRule4_v2fractional_complex : CRule.HoldsFX listRule4.heads listRule4 .complex :=
  ⟨by simp [Supported, listRule4.heads], fun E _ => listRule4_holdsF (Laws.complexWith E)⟩

theorem listRule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule5.conditions listRule5.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule5.conditions F' listRule5.result listRule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = (a) *
      ((1 + (((2 * c) * P.pow (x) (n)) * (b)⁻¹))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_under (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope_under (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := (((2 * c) * (n * P.pow x (n + -1))) *
      (b)⁻¹)) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * h5

theorem listRule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule5.conditions listRule5.body listRule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule5] at hc'
  simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [listRule5] at hv
      grind)).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add (1)).congr fun
        v => by
      slope_values [listRule5]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule5.heads]) listRule5_cut (.inl rfl)
    fun E => listRule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule5]))

end OSR.Rubi.S1_2_3_2
