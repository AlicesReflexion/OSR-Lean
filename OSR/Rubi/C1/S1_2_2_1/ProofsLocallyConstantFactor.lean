module

public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rubi.C1.S1_2_2_1.Stated4
public import OSR.Rubi.C1.S1_2_2_1.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.2.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule7] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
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

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_holdsF (Laws.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_holdsF (Laws.complexWith E)⟩

theorem listRule1_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result
      listRule1.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule1] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨n, h⟩ := hc.2.1
  have e : 4 * c * (a + b * x ^ 2 + c * x ^ 4) = (b + 2 * c * x ^ 2) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ hF
  have w0 : b + 2 * c * x ^ 2 ≠ 0 := by grind
  have d : P.powDefined (b + 2 * c * x ^ 2) (2 * p) := by
    rw [show 2 * p = ((2 * n + 1 : ℤ) : 𝕜) by push_cast; grind]
    exact L.pow.int_defined _ _ w0
  have h1 := L.alg.ne_zero _ _ d
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule1_fractional_real : listRule1.HoldsF .real :=
  listRule1_holdsF (Laws.real)

theorem listRule1_fractional_complex : listRule1.HoldsF .complex :=
  listRule1_holdsF (Laws.complex)

theorem rule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule8.conditions rule8.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n"))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule8.conditions F' rule8.result rule8.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule8] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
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
  · linear_combination (I.ext.fn "u" [x]) * h5

theorem rule8_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule8.conditions rule8.body rule8.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule8] at hc'
  simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule8] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule8] at hv
      grind)).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add (1)).congr fun
        v => by
      slope_values [rule8]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule8.heads]) rule8_cut (.inl rfl)
    fun E => rule8_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule8]))

theorem listRule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule2.conditions listRule2.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.int 2))) (.pow (.var "b") (.int (-1))))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule2.conditions F' listRule2.result listRule2.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule2] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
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
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (a) * ((1 + (((2 * c) * (x) ^ 2) * (b)⁻¹))) ^ 2
      := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_under (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope_under (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (((2 * c) * (2 * x ^ 1 * 1)) * (b)⁻¹)) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination 1 * h5

theorem listRule2_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule2.conditions listRule2.body listRule2.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule2] at hc'
  simp only [listRule2, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule2] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := (2 * (env "c")) * ((env "b"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [listRule2]
      ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule2_v2fractional_complex : CRule.HoldsFX listRule2.heads listRule2 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule2.heads]) listRule2_cut (.inl rfl)
    fun E => listRule2_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule2]))

theorem rule20_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule20.conditions rule20.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule20.conditions F' rule20.result rule20.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule20] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain ⟨hz0, hz1⟩ := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * P.pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : (a + (c * P.pow (x) ((2 * n)))) = (1) * (((d + (e * P.pow (x) (n)))) *
      (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := (c * ((2 * n) * P.pow x ((2 * n) + -1))))
      (v' := (e * (n * P.pow x (n + -1)))) (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0
      e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "u" [x]) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rule20_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule20.conditions rule20.body rule20.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule20] at hc'
  simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule20] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule20] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule20]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule20] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule20] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rule20]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20.heads]) rule20_cut (.inl rfl)
    fun E => rule20_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule20]))

theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule19.conditions rule19.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule19.conditions F' rule19.result rule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain ⟨hz0, hz1⟩ := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * P.pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) p := by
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
  have e0 : ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = (1) *
      (((d + (e * P.pow (x) (n)))) * (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (v' := (e * (n * P.pow x (n + -1))))
      (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "u" [x]) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule19] at hc'
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule19] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule19] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule19]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule19] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule19] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rule19]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19.heads]) rule19_cut (.inl rfl)
    fun E => rule19_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule19]))

theorem rule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule6.conditions rule6.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule6.conditions F' rule6.result rule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule6] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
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
  have e0 : (e ^ 2 * c⁻¹) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((d + (e * P.pow (x) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p *
      (P.pow ((d + (e * P.pow (x) (n)))) (2 * p))⁻¹ * P.pow ((d + (e * P.pow (x) (n)))) (2 * p) =
      P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := (e * (n * P.pow x (n + -1)))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (q) ((2 * p)) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · rw [g0']; linear_combination (u) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) * h5

theorem rule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6.conditions rule6.body rule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule6] at hc'
  simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule6] at hv ⊢
      grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule6] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rule6]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6.heads]) rule6_cut (.inl rfl)
    fun E => rule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6]))

theorem rule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule13.conditions rule13.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule13.conditions F' rule13.result rule13.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule13] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (c * (x) ^ 4))) 2 := by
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
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2 * (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ *
      (I.root ((1 + ((c * (x) ^ 4) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (c * (x) ^ 4))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (c * (4 * x ^ 3 * 1))) (v' := ((c * (4 * x ^ 3 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination ((d + (e * (x) ^ 2))) * h5

theorem rule13_v2fractional_real : CRule.HoldsFX rule13.heads rule13 .real := by
  refine ⟨by simp [Supported, rule13.heads], fun E _ => rule13_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule13] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q2
      slope_values [rule13] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule13_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule13.conditions rule13.body rule13.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule13] at hc'
  simp only [rule13, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule13] at hv ⊢
      try grind,
      (((varies_fourth t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rule13] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule13] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule13.heads]) rule13_cut (.inl rfl)
    fun E => rule13_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule13]))

theorem rule27_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule27.conditions rule27.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule27.conditions F' rule27.result rule27.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule27] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  have q1 := hc
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)
      (P.pow (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := slope_monomial u0n v00n x0
      (by
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule27_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule27.conditions rule27.body rule27.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule27] at hc'
  simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule27] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule27]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule27] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rule27]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule27.heads]) rule27_cut (.inl rfl)
    fun E => rule27_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule27]))

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule9.conditions rule9.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule9.conditions F' rule9.result rule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule9] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨hD, hx, hQ⟩ := hF
  obtain ⟨dx, hD⟩ := hD
  obtain rfl : p = -q := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := (L.alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hX
  have sc : a + c * P.pow x (2 * n) =
      (-1 * e ^ 2 * c⁻¹)⁻¹ * ((d + e * P.pow x n) * (d + -1 * e * P.pow x n)) := by
    rw [hX]
    field_simp
    first
      | linear_combination q2
      | linear_combination -q2
  have hk : (∃ j : ℤ, q = j) ∨ I.lt 0 (-1 * e ^ 2 * c⁻¹) := q5.imp id And.right
  have hK : P.powDefined (-1 * e ^ 2 * c⁻¹) q := by
    rcases hk with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ j k0
    · exact J.pos _ _ h
  have hD2 := L.dom_neg hD
  obtain ⟨-, sg⟩ := L.take_conjugates J (z := e * P.pow x n)
    (q4.imp (fun ⟨j, hj⟩ => ⟨-j, by rw [hj]; push_cast; rfl⟩) id) rfl (by ring) (by
      rcases hk with ⟨j, hj⟩ | h
      · exact .inl ⟨-j, by rw [hj]; push_cast; rfl⟩
      · exact .inr (J.pos_inv _ h)) sc hQ hD2 hz
  try rw [show (-1 : 𝕜) * q = -q by ring]
  refine ⟨⟨dx, hz⟩, by grind, ?_⟩
  rw [sg, (J.inv _ _ hK).2, L.pow_neg hD]
  have n1 := L.pow_ne hD
  field_simp

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real := by
  refine ⟨by simp [Supported, rule9.heads], fun E _ => rule9_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule9] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨⟨dx, hD⟩, -, hQ⟩ := hx
  obtain rfl : p = -q := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := ((Laws.realWith E).alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : ℝ) = 2 * n by push_cast; ring] at hX
  have sc : (-1 * e ^ 2 * c⁻¹) * (a + c * (PowerExt.realWith E).pow x (2 * n)) =
      (d + e * (PowerExt.realWith E).pow x n) * (d + -1 * e * (PowerExt.realWith E).pow x n) := by
    rw [hX]
    field_simp
    first
      | linear_combination q2
      | linear_combination -q2
  have hz : ∀ j : ℤ, q = j → (PowerExt.realWith E).powDefined
      (d + -1 * e * (PowerExt.realWith E).pow x n) (-q) := fun j hj =>
    .inr ⟨right_ne_zero_of_mul (sc ▸ mul_ne_zero k0 ((Laws.realWith E).pow.ne_zero _ _ hQ)), -j, by
      rw [hj]; push_cast; rfl⟩
  rcases hD with h1 | ⟨-, j, hj⟩
  · rcases hQ with h2 | ⟨-, j, hj⟩
    · rcases q5 with ⟨j, hj⟩ | h3
      · exact hz j hj
      · have h4 := mul_pos (show 0 < -1 * e ^ 2 * c⁻¹ from h3.2) h2
        rw [sc] at h4
        exact .inl ((mul_pos_iff_of_pos_left h1).1 h4)
    · exact hz (-j) (by push_cast; linear_combination -hj)
  · exact hz j hj

theorem rule9_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule9.conditions rule9.body rule9.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule9] at hc'
  simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule9] at hv
      grind)).const_mul (c := ((-1) * (env "e"))) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [rule9]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule9.heads]) rule9_cut (.inl rfl)
    fun E => rule9_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule9]))

end OSR.Rubi.S1_2_2_1
