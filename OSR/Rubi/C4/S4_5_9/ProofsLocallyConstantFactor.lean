module

public import OSR.Rubi.C4.S4_5_9.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.5.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_5_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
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
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FnDeriv.sec L.fn hd rfl
  have hx : P.powDefined (I.fn .sec ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .sec ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .sec ((d + (e * x)))) n *
      P.pow (I.fn .sec ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n) + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .sec ((d + (e * x)))) n = y, P.pow (I.fn .sec ((d + (e * x)))) (n + -1) =
      y' at *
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
      (((Varies.power (E := E) (n := (env "n")) (varies_secant (E := E) (t := t) (a := (env "d"))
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
        (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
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
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FnDeriv.csc L.fn hd rfl
  have hx : P.powDefined (I.fn .csc ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .csc ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .csc ((d + (e * x)))) n *
      P.pow (I.fn .csc ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n) + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .csc ((d + (e * x)))) n = y, P.pow (I.fn .csc ((d + (e * x)))) (n + -1) =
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
      (((Varies.power (E := E) (n := (env "n")) (varies_cosecant (E := E) (t := t) (a := (env "d"))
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

theorem rule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule13.conditions rule13.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule13.conditions F' rule13.result rule13.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule13] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FnDeriv.sec L.fn hd rfl
  have hx : P.powDefined (I.fn .sec ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .sec ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .sec ((d + (e * x)))) n *
      P.pow (I.fn .sec ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n) + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .sec ((d + (e * x)))) n = y, P.pow (I.fn .sec ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .sec ((d + (e * x)))) (m)) * h5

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
      (((Varies.power (E := E) (n := (env "n")) (varies_secant (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule13] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule13] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule13]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule13.heads]) rule13_cut (.inl rfl)
    fun E => rule13_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule13]))

theorem rule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule14.conditions rule14.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule14.conditions F' rule14.result rule14.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule14] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FnDeriv.csc L.fn hd rfl
  have hx : P.powDefined (I.fn .csc ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .csc ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .csc ((d + (e * x)))) n *
      P.pow (I.fn .csc ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .csc ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .csc ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .csc ((d + (e * x)))) ((2 * n) + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .csc ((d + (e * x)))) (n + -1) *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .csc ((d + (e * x)))) n = y, P.pow (I.fn .csc ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .csc ((d + (e * x)))) (m)) * h5

theorem rule14_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule14.conditions rule14.body rule14.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule14] at hc'
  simp only [rule14, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule14] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cosecant (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule14] at hv
      grind)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule14] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule14]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule14.heads]) rule14_cut (.inl rfl)
    fun E => rule14_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule14]))

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .sec (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FnDeriv.sec L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .sec ((d + (e * x))))) +
      (c * (I.fn .sec ((d + (e * x)))) ^ 2)) n := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.fn .sec ((d + (e * x))))) +
      (c * (I.fn .sec ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .sec ((d + (e * x))))) + (c * (I.fn .sec ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .sec ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .sec ((d + (e * x))))) + (c * (I.fn .sec ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))) +
      (c * (2 * I.fn .sec ((d + (e * x))) ^ 1 * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) *
      (e * 1)))))) (w' := ((2 * c) * ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))
      u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .sec ((d + (e * x)))))) * h5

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
      (((varies_secant (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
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
        (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule24.conditions F' rule24.result rule24.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule24] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have hd : I.fnDefined .csc (d + (e * x)) := by grind
  have hf := FnDeriv.csc L.fn hd rfl
  have h1 : P.powDefined ((a + (b * I.fn .csc ((d + (e * x))))) +
      (c * (I.fn .csc ((d + (e * x)))) ^ 2)) n := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.fn .csc ((d + (e * x))))) +
      (c * (I.fn .csc ((d + (e * x)))) ^ 2)) = ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) ^ 2 :=
      by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.fn .csc ((d + (e * x))))) + (c * (I.fn .csc ((d + (e * x)))) ^ 2)))
      n * (P.pow ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.fn .csc ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.fn .csc ((d + (e * x))))) + (c * (I.fn .csc ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) *
      (e * 1))) + (c * (2 * I.fn .csc ((d + (e * x))) ^ 1 *
      ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1))))))
      (w' := ((2 * c) * ((-(I.fn .csc (d + (e * x)) * I.fn .cot (d + (e * x)))) * (e * 1)))) u0 w0
      e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.fn .csc ((d + (e * x)))))) * h5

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
      (((varies_cosecant (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)
        (hF.mono fun v hv => by
      slope_values [rule24] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule24]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24.heads]) rule24_cut (.inl rfl)
    fun E => rule24_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule24]))

end OSR.Rubi.S4_5_9
