module

public import OSR.Rubi.C9.S9_3.Stated
public import OSR.Rubi.C9.S9_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 9.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S9_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule66_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body rule66.result rule66.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule66] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p, env "u"
      = u at *
  obtain ⟨rfl, _, ⟨k, hk⟩, _⟩ := hc
  obtain ⟨⟨hx, -⟩, hd⟩ := hF
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : 4 * c * (a + b * P.pow x n + c * P.pow x (2 * n)) = (b + 2 * c * P.pow x n) ^ 2 := by
    grind
  have h4 : (4 : 𝕜) * c ≠ 0 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h5⟩ := L.square_half (p := p) hk h4 hd e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule66_fractional_real : rule66.HoldsF .real :=
  rule66_holdsF (Laws.real)

theorem rule66_fractional_complex : rule66.HoldsF .complex :=
  rule66_holdsF (Laws.complex)

theorem rule49_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule49.conditions rule49.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
        (.pow (.var "x") (.var "n")))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule49.conditions F' rule49.result rule49.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule49] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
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
  have e0 : (4 * c) * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (x) (n)))) ^ 2 := by grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (x) (n)))) (2 * p))⁻¹ * P.pow ((b + ((2 * c) * P.pow (x) (n))))
      (2 * p) = P.pow (((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) (w' := ((2 * c) * (n * P.pow x (n + -1)))) u0 w0 e0
      (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (I.ext.fn "u" [x]) * h5

theorem rule49_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule49.conditions rule49.body rule49.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule49] at hc'
  simp only [rule49, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule49] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule49] at hv
      grind)).const_mul (c := (2 * (env "c"))) (by grind)).const_add ((env "b"))).congr fun v => by
      slope_values [rule49]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule49.heads]) rule49_cut (.inl rfl)
    fun E => rule49_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule49]))

theorem rule43_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule43.conditions rule43.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "b") (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule43.conditions F' rule43.result rule43.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule43] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a0.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerValue.int L x0 (-1)).add L (a0.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) (p)
      (P.pow ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d8 := v00.1
  have e0 : (a + (b * P.pow (x) (n))) = (b) * P.pow x (n) *
      ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹))) := by
    try simp only [w2, w3, w5, w6]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a + (b * P.pow (x) (n)))) (p) (P.pow ((a + (b * P.pow (x) (n)))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((b * (n * P.pow x (n + -1)))) * ((a + (b * P.pow (x) (n))))⁻¹ = (n) * x⁻¹ +
      (((a * (((-1) * n) * P.pow x (((-1) * n) + -1))) * (b)⁻¹)) *
      ((1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹)))⁻¹ := slope_monomial u0n v00n x0 (by
    try simp only [w2, w3, w5, w6]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c101 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (1 + ((a * P.pow (x) (((-1) * n))) * (b)⁻¹)) = v0b at *
    try simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule43_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule43.conditions rule43.body rule43.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule43] at hc'
  simp only [rule43, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule43] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule43]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule43] at hv ⊢
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v (((-1) * (env "n"))) :=
        (((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      all_goals try grind,
      (((varies_power (E := E) (n := ((-1) * (env "n"))) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule43] at hv
      all_goals have L := Laws.complexWith E
      all_goals have b0 : (PowerExt.complexWith E).powDefined v (((-1) * (env "n"))) :=
        (((PowerValue.self (P := PowerExt.complexWith E) (x := v) (a := (env "n")) (by grind)).zpow
          L (-1)).congr (by push_cast; ring)).1
      grind)).const_mul (c := (env "a") * ((env "b"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rule43]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule43.heads]) rule43_cut (.inl rfl)
    fun E => rule43_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule43]))

end OSR.Rubi.S9_3
