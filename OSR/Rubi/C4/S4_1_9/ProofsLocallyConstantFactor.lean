module

public import OSR.Rubi.C4.S4_1_9.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-!
# Rubi section 4.1.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S4_1_9

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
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
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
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
      (((Varies.power (E := E) (n := (env "n")) (varies_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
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
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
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
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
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
      (((Varies.power (E := E) (n := (env "n")) (varies_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule4] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule4]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule4.heads]) rule4_cut (.inl rfl)
    fun E => rule4_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule4]))

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule9.conditions rule9.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule9.conditions F' rule9.result rule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule9] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.sin ((d + (e * x)))) (m)) * h5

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
      (((Varies.power (E := E) (n := (env "n")) (varies_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule9] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule9]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule9.heads]) rule9_cut (.inl rfl)
    fun E => rule9_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule9]))

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.cos ((d + (e * x)))) (m)) * h5

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule10] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule10] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule10]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule19.conditions rule19.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule19.conditions F' rule19.result rule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.cos ((d + (e * x)))) (m)) * h5

theorem rule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule19] at hc'
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule19] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule19] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule19]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19.heads]) rule19_cut (.inl rfl)
    fun E => rule19_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule19]))

theorem rule20_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule20.conditions rule20.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule20.conditions F' rule20.result rule20.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule20] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.sin ((d + (e * x)))) (m)) * h5

theorem rule20_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule20.conditions rule20.body rule20.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule20] at hc'
  simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule20] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule20] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule20]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule20.heads]) rule20_cut (.inl rfl)
    fun E => rule20_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule20]))

theorem rule29_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule29.conditions rule29.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule29.conditions F' rule29.result rule29.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule29] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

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
      (((Varies.power (E := E) (n := (env "n")) (varies_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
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
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule30.conditions F' rule30.result rule30.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule30] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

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
      (((Varies.power (E := E) (n := (env "n")) (varies_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule30] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule30]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30.heads]) rule30_cut (.inl rfl)
    fun E => rule30_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule30]))

theorem rule39_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule39.conditions rule39.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule39.conditions F' rule39.result rule39.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule39] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .cot ((d + (e * x)))) (m)) * h5

theorem rule39_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule39.conditions rule39.body rule39.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule39] at hc'
  simp only [rule39, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule39] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_sine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule39] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule39]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule39.heads]) rule39_cut (.inl rfl)
    fun E => rule39_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule39]))

theorem rule40_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule40.conditions rule40.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule40.conditions F' rule40.result rule40.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule40] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hz0 := hz
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3 q4 q5
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

theorem rule40_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule40.conditions rule40.body rule40.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule40] at hc'
  simp only [rule40, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule40] at hv ⊢
      try grind,
      (((Varies.power (E := E) (n := (env "n")) (varies_cosine (E := E) (t := t) (a := (env "d"))
        (b := (env "e")) (by simp_all)) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule40] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule40]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule40.heads]) rule40_cut (.inl rfl)
    fun E => rule40_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule40]))

theorem rule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule47.conditions rule47.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule47.conditions F' rule47.result rule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule47] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2)) n
      := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.sin ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.sin ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.sin ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (I.cos (d + (e * x)) * (e * 1))) +
      (c * (2 * I.sin ((d + (e * x))) ^ 1 * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (I.cos (d + (e * x)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.sin ((d + (e * x)))))) * h5

theorem rule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule47.conditions rule47.body rule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule47] at hc'
  simp only [rule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule47] at hv ⊢
      try grind,
      (((varies_sine (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)).const_mul
        (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule47]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule47.heads]) rule47_cut (.inl rfl)
    fun E => rule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule47]))

theorem rule48_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule48.conditions rule48.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    AntiderivRecHoldsF I P "x" rule48.conditions F' rule48.result rule48.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule48] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2)) n
      := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (4 * c) * ((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.cos ((d + (e * x)))))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.cos ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.cos ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (-I.sin (d + (e * x)) * (e * 1))) +
      (c * (2 * I.cos ((d + (e * x))) ^ 1 * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (-I.sin (d + (e * x)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.cos ((d + (e * x)))))) * h5

theorem rule48_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule48.conditions rule48.body rule48.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule48] at hc'
  simp only [rule48, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule48] at hv ⊢
      try grind,
      (((varies_cosine (E := E) (t := t) (a := (env "d")) (b := (env "e")) (by simp_all)).const_mul
        (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule48]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule48.heads]) rule48_cut (.inl rfl)
    fun E => rule48_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule48]))

end OSR.Rubi.S4_1_9
