module

public import OSR.Rubi.C4.S4_3_9.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.3.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_3_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule3.conditions F' rule3.result rule3.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule3] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FnDeriv.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rule3_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule3.conditions rule3.body rule3.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule3] at hc'
  simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule3] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_tangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule3] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule3] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule3]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule3.heads]) rule3_cut (.inl rfl)
    fun E => rule3_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule3]))

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule4.conditions rule4.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule4.conditions F' rule4.result rule4.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule4] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FnDeriv.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

theorem rule4_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule4.conditions rule4.body rule4.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule4] at hc'
  simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule4] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cotangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule4] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule4] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule4]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule4.heads]) rule4_cut (.inl rfl)
    fun E => rule4_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule4]))

theorem rule17_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule17.conditions rule17.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule17.conditions F' rule17.result rule17.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule17] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FnDeriv.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rule17_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule17.conditions rule17.body rule17.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule17] at hc'
  simp only [rule17, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule17] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_tangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule17] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule17] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule17]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule17.heads]) rule17_cut (.inl rfl)
    fun E => rule17_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule17]))

theorem rule18_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule18.conditions rule18.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule18.conditions F' rule18.result rule18.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule18] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FnDeriv.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rule18_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule18.conditions rule18.body rule18.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule18] at hc'
  simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule18] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cotangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule18] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule18] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule18]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule18.heads]) rule18_cut (.inl rfl)
    fun E => rule18_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule18]))

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FnDeriv.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23] at hc'
  simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule23] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_tangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule23] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule23] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule23]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) rule23_cut (.inl rfl)
    fun E => rule23_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule23]))

theorem rule24_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule24.conditions rule24.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule24.conditions F' rule24.result rule24.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule24] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FnDeriv.cot L.fn hd rfl
  have hx : P.powDefined (I.fn .cot ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .cot ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .cot ((d + (e * x)))) n *
      P.pow (I.fn .cot ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .cot ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .cot ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .cot ((d + (e * x)))) ((2 * n) + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .cot ((d + (e * x)))) (n + -1) *
      ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .cot ((d + (e * x)))) n = y, P.pow (I.fn .cot ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rule24_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule24.conditions rule24.body rule24.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule24] at hc'
  simp only [rule24, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule24] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cotangent (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule24] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule24] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule24]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24.heads]) rule24_cut (.inl rfl)
    fun E => rule24_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule24]))

theorem rule29_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule29.conditions rule29.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule29.conditions F' rule29.result rule29.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule29] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FnDeriv.tan L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2)) n
      := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.tan ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.tan ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.tan ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.tan ((d + (e * x))))) + (c * (I.tan ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))) +
      (c * (2 * I.tan ((d + (e * x))) ^ 1 * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))))
      (w' := ((2 * c) * ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.tan ((d + (e * x)))))) * h5

theorem rule29_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule29.conditions rule29.body rule29.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule29] at hc'
  simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule29] at hv ⊢
      try grind,
      (((varies_tangent (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule29] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule29]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule29.heads]) rule29_cut (.inl rfl)
    fun E => rule29_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule29]))

theorem rule30_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule30.conditions rule30.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule30.conditions F' rule30.result rule30.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule30] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .cot (d + (e * x)) := by grind
  have hf := FnDeriv.cot L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .cot ((d + (e * x))))) +
      (c * (I.fn .cot ((d + (e * x)))) ^ 2)) n := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.fn .cot ((d + (e * x))))) +
      (c * (I.fn .cot ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .cot ((d + (e * x))))) + (c * (I.fn .cot ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .cot ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .cot ((d + (e * x))))) + (c * (I.fn .cot ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))) +
      (c * (2 * I.fn .cot ((d + (e * x))) ^ 1 * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1))))))
      (w' := ((2 * c) * ((-(1 + I.fn .cot (d + (e * x)) ^ 2)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .cot ((d + (e * x)))))) * h5

theorem rule30_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30.conditions rule30.body rule30.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule30] at hc'
  simp only [rule30, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule30] at hv ⊢
      try grind,
      (((varies_cotangent (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule30] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule30]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30.heads]) rule30_cut (.inl rfl)
    fun E => rule30_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule30]))

end OSR.Rubi.S4_3_9
