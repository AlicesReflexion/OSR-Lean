module

public import OSR.Rubi.C7.S7_3_6.StatedLocallyConstantFactor
public import OSR.Toolkit.ArccothExponential
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 7.3.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S7_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule12_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule12.conditions rule12.body F'
      [((.var "x"), (.var "p")), ((.app2 .add (.int 1) (.app2 .mul
        (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule12.conditions F' rule12.result rule12.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule12] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have a0 : PowerValue P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + ((c * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((c * x) * (d)⁻¹))) (p) (P.pow ((1 + ((c * x) * (d)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * (x)⁻¹)) = (d) * x⁻¹ * ((1 + ((c * x) * (d)⁻¹))) := by
    all_goals try generalize P.pow x (p) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * (x)⁻¹))) (p) (P.pow ((c + (d * (x)⁻¹))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * (x) ^ (-2 : ℤ) * 1))) * ((c + (d * (x)⁻¹)))⁻¹ = ((-1)) * x⁻¹ +
      (((c * 1) * (d)⁻¹)) * ((1 + ((c * x) * (d)⁻¹)))⁻¹ := slope_monomial u0n v00n x0 (by
    generalize P.pow x (p) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * (x)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + ((c * x) * (d)⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (p) = y0 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule12_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule12.conditions rule12.body rule12.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule12] at hc'
  simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule12] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule12]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule12] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "c") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule12]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule12.heads]) rule12_cut (.inl rfl)
    fun E => rule12_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule12]))

theorem rule40_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule40.conditions rule40.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule40.conditions F' rule40.result rule40.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule40] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p)
      (P.pow ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (c + (d * ((x) ^ 2)⁻¹)) = (d) * (x ^ 2)⁻¹ * ((1 + (((-1) * (a) ^ 2) * (x) ^ 2))) := by
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * ((x) ^ 2)⁻¹))) (p) (P.pow ((c + (d * ((x) ^ 2)⁻¹))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * ((-1) * ((x) ^ 2) ^ (-2 : ℤ) * (2 * x ^ 1 * 1)))) * ((c + (d * ((x) ^ 2)⁻¹)))⁻¹ =
      ((-2)) * x⁻¹ + ((((-1) * (a) ^ 2) * (2 * x ^ 1 * 1))) * ((1 + (((-1) * (a) ^ 2) * (x) ^ 2)))⁻¹
      := slope_monomial u0n v00n x0 (by
    generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * ((x) ^ 2)⁻¹)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (((-1) * (a) ^ 2) * (x) ^ 2)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize P.pow x ((2 * p)) = y0 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule40_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule40.conditions rule40.body rule40.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule40] at hc'
  simp only [rule40, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule40] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule40]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule40] at hv ⊢,
      (((Varies.sq t).const_mul (c := ((-1) * ((env "a")) ^ 2)) (by grind)).const_add (1)).congr fun
        v => by
      slope_values [rule40]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule40.heads]) rule40_cut (.inl rfl)
    fun E => rule40_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule40]))

theorem rule76_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule76.conditions rule76.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow
        (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule76.conditions F' rule76.result rule76.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule76] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨q1, q2⟩ := hc
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have d1 := a0.1
  have dv00 : P.powDefined ((1 + ((-1) * (((a) ^ 2 * (x) ^ 2))⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((-1) * (((a) ^ 2 * (x) ^ 2))⁻¹))) (p)
      (P.pow ((1 + ((-1) * (((a) ^ 2 * (x) ^ 2))⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (c + (d * (x) ^ 2)) = (d) * x ^ 2 * ((1 + ((-1) * (((a) ^ 2 * (x) ^ 2))⁻¹))) := by
    first | done | linear_combination (norm := (field_simp; ring1)) (1 * (a ^ 2)⁻¹) * q1
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((c + (d * (x) ^ 2))) (p) (P.pow ((c + (d * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * (2 * x ^ 1 * 1))) * ((c + (d * (x) ^ 2)))⁻¹ = (2) * x⁻¹ +
      ((((-1) * 1) * ((-1) * (((a) ^ 2 * (x) ^ 2)) ^ (-2 : ℤ) * ((a) ^ 2 * (2 * x ^ 1 * 1))))) *
      ((1 + ((-1) * (((a) ^ 2 * (x) ^ 2))⁻¹)))⁻¹ := slope_monomial u0n v00n x0 (by
    generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + ((-1) * (((a) ^ 2 * (x) ^ 2))⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize P.pow x ((2 * p)) = y0 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule76_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule76.conditions rule76.body rule76.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule76] at hc'
  simp only [rule76, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule76] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule76]
      try ring⟩
  · exact ⟨(hF.and (eventually_ne_nhds t0)).mono fun v hv => by
      obtain ⟨hv, v0⟩ := hv
      slope_values [rule76] at hv ⊢
      grind,
      (((((Varies.sq t).const_mul (c := ((env "a")) ^ 2) (by grind)).inv
        ((eventually_ne_nhds t0).mono fun v hv => by
      have v0 : v ≠ 0 := hv
      first
        | exact mul_ne_zero (by grind) v0
        | exact mul_ne_zero (by grind) (pow_ne_zero _ v0)
        | exact pow_ne_zero _ v0
        | exact v0)).const_mul (c := ((-1) * 1)) (by grind)).const_add (1)).congr fun v => by
      slope_values [rule76]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule76_v2fractional_complex : CRule.HoldsFX rule76.heads rule76 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule76.heads]) rule76_cut (.inl rfl)
    fun E => rule76_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule76]))

theorem rule83_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : FunLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule83.conditions rule83.body F'
      [((.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))),
        (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule83.conditions F' rule83.result rule83.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule83] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨q1, q2⟩ := hc
  have ew : -1 + a * c + b * c * x = -1 + c * (a + b * x) := by ring
  have ev : 1 + a * c + b * c * x = 1 + c * (a + b * x) := by ring
  rw [ew] at hz
  simp only [ew, ev]
  have w0 : c * (a + b * x) ≠ 0 := by grind
  obtain ⟨d1, d2, d3, -, -, -, e1, e2⟩ := L.exp_arccoth J w0 (by grind) hz
  have n1 := L.pow_ne d1
  have n2 := L.pow_ne d2
  have n3 := L.pow_ne d3
  have n4 := L.pow_ne hz
  have w1 := L.pow.ne_zero _ _ d2
  have k1 : ∀ w : 𝕜, w ≠ 0 → 1 + 1 * w⁻¹ = (1 + w) * w⁻¹ := fun w h => by
    field_simp
    ring
  refine ⟨?_, by grind, ?_, ?_⟩
  · first
      | exact ⟨d2, hz, n4⟩
      | exact ⟨⟨by grind, d2⟩, hz, n4⟩
      | grind
  · rw [k1 _ w0]
    generalize a + b * x = y at *
    obtain ⟨c0, y0⟩ := mul_ne_zero_iff.1 w0
    have e := mul_inv_cancel₀ (show 1 + y * c ≠ 0 by rwa [mul_comm])
    field_simp
    ring_nf
    linear_combination (-(n * b)) * e
  · rw [one_mul, e2, ← e1]
    field_simp

theorem rule83_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule83.conditions rule83.body rule83.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule83] at hc'
  simp only [rule83, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule83] at hv ⊢,
      (((Varies.var t).const_mul (c := ((env "b") * (env "c"))) (by grind)).const_add
        (((-1) + ((env "a") * (env "c"))))).congr fun v => by
      slope_values [rule83]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule83_v2fractional_complex : CRule.HoldsFX rule83.heads rule83 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule83.heads]) rule83_cut (.inl rfl)
    fun E => rule83_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule83]))

theorem rule85_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : FunLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule85.conditions rule85.body F'
      [((.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.var "a") (.var "c")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))),
        (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule85.conditions F' rule85.result rule85.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule85] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n at *
  obtain ⟨q1, q2⟩ := hc
  have ew : -1 + a * c + b * c * x = -1 + c * (a + b * x) := by ring
  have ev : 1 + a * c + b * c * x = 1 + c * (a + b * x) := by ring
  rw [ew] at hz
  simp only [ew, ev]
  have w0 : c * (a + b * x) ≠ 0 := by grind
  obtain ⟨d1, d2, d3, -, -, -, e1, e2⟩ := L.exp_arccoth J w0 (by grind) hz
  have n1 := L.pow_ne d1
  have n2 := L.pow_ne d2
  have n3 := L.pow_ne d3
  have n4 := L.pow_ne hz
  have w1 := L.pow.ne_zero _ _ d2
  have k1 : ∀ w : 𝕜, w ≠ 0 → 1 + 1 * w⁻¹ = (1 + w) * w⁻¹ := fun w h => by
    field_simp
    ring
  refine ⟨?_, by grind, ?_, ?_⟩
  · first
      | exact ⟨d2, hz, n4⟩
      | exact ⟨⟨by grind, d2⟩, hz, n4⟩
      | grind
  · rw [k1 _ w0]
    generalize a + b * x = y at *
    obtain ⟨c0, y0⟩ := mul_ne_zero_iff.1 w0
    have e := mul_inv_cancel₀ (show 1 + y * c ≠ 0 by rwa [mul_comm])
    field_simp
    ring_nf
    linear_combination (-(n * b)) * e
  · rw [one_mul, e2, ← e1]
    field_simp

theorem rule85_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule85.conditions rule85.body rule85.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule85] at hc'
  simp only [rule85, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule85] at hv ⊢,
      (((Varies.var t).const_mul (c := ((env "b") * (env "c"))) (by grind)).const_add
        (((-1) + ((env "a") * (env "c"))))).congr fun v => by
      slope_values [rule85]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule85_v2fractional_complex : CRule.HoldsFX rule85.heads rule85 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule85.heads]) rule85_cut (.inl rfl)
    fun E => rule85_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule85]))

theorem rule86_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : FunLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule86.conditions rule86.body F'
      [((.app2 .add (.app2 .add (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))),
        (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))),
        ((.app2 .add (.app2 .add (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))),
        (.var "p")), ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a")))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))),
        (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.var "a")))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule86.conditions F' rule86.result rule86.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule86] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" =
      p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨⟨hu, g1⟩, w0, g2⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨a0, k0⟩ := q4
  have c0 : c ≠ 0 := left_ne_zero_of_mul k0
  have hk : (∃ j : ℤ, p = j) ∨ I.lt 0 (c * (1 + -1 * a ^ 2)⁻¹) := q3.imp id And.right
  have eb : c + d * x + e * x ^ 2 =
      c * (1 + -1 * a ^ 2)⁻¹ * ((1 + (a + b * x)) * (1 - (a + b * x))) := by
    have k1 := mul_inv_cancel₀ a0
    refine mul_left_cancel₀ (pow_ne_zero 2 q5) ?_
    have k2 : b ^ 2 * (c * (1 + -1 * a ^ 2)⁻¹) = -e := by
      linear_combination (1 + -1 * a ^ 2)⁻¹ * q2 - e * k1
    linear_combination b * x * q1 + q2 - ((1 + (a + b * x)) * (1 - (a + b * x))) * k2
  have ew : -1 + a + b * x = -1 + (a + b * x) := by ring
  have ev : 1 + a + b * x = 1 + (a + b * x) := by ring
  have em : 1 + -1 * a + -1 * b * x = 1 - (a + b * x) := by ring
  rw [ew] at h1 h2
  rw [em] at h3 h4
  rw [eb] at g1 ⊢
  simp only [ew, ev, em]
  generalize a + b * x = w at *
  obtain ⟨d1, d2, d3, d4, d5, e1, -, e2⟩ := L.exp_arccoth J w0 g2 h1
  have w1 := L.pow.ne_zero _ _ d2
  have w2 := L.pow.ne_zero _ _ h3
  have w3 := L.pow.ne_zero _ _ h1
  have d6 := J.shift 1 w p J.one (by
    have := J.shift 1 (-1 + w) p J.one h2 (by simpa using w0)
    simpa using this) w1
  obtain ⟨m1, m2⟩ := J.conj 1 w p J.one d6 h4
  obtain ⟨m3, m4⟩ := L.alg.mul_base _ _ _ hk g1 m1
  obtain ⟨m5, m6⟩ := L.alg.add _ _ _ d6 d2
  obtain ⟨m7, m8⟩ := L.alg.add _ _ _ h4 (L.dom_neg h3)
  have ep : p + -1 * n * 2⁻¹ = p + -(n * 2⁻¹) := by ring
  rw [ep]
  have n1 := L.pow_ne h3
  have n2 := L.pow_ne h1
  refine ⟨⟨⟨hu, m7⟩, m5⟩, by grind, ?_, ?_⟩
  · have w4 : 1 - w = -(-1 + w) := by ring
    rw [w4]
    field_simp
    ring
  · rw [e2, m4, m2, m6, m8, L.pow_neg h3]
    generalize I.ext.fn "u" [x] = u
    generalize P.pow (w * (1 + w)⁻¹) (n * 2⁻¹) = A at *
    generalize P.pow ((1 + w) * w⁻¹) (n * 2⁻¹) = B at *
    have e3 := mul_inv_cancel₀ n1
    generalize P.pow (c * (1 + -1 * a ^ 2)⁻¹) p = K, P.pow (1 - w) (n * 2⁻¹) = M,
      P.pow (-1 + w) (n * 2⁻¹) = U, P.pow (1 - w) p = T, P.pow (1 + w) p = S,
      P.pow (1 + w) (n * 2⁻¹) = V at *
    linear_combination (K * u * T * S * V * U⁻¹ * M * M⁻¹) * e1 + K * u * T * S * V * U⁻¹ * e3

theorem rule86_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule86.conditions rule86.body rule86.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule86] at hc'
  simp only [rule86, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule86] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "b")) (by grind)).const_add (((-1) + (env "a")))).congr
        fun v => by
      slope_values [rule86]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule86] at hv ⊢,
      (((Varies.var t).const_mul (c := ((-1) * (env "b"))) (by grind)).const_add
        ((1 + ((-1) * (env "a"))))).congr fun v => by
      slope_values [rule86]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule86.heads]) rule86_cut (.inl rfl)
    fun E => rule86_holdsF (FunLaws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule86]))

theorem rule34_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : FunLaws I P) :
    AntiderivRecHoldsF I P "x" rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule34] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain ⟨⟨u0, hT⟩, hA⟩ := hF
  obtain ⟨hV, hU⟩ := (L.arctanh_pow _ p hA)
  obtain ⟨hV2, hU2, n0, ex⟩ := L.exp_arctanh_half n hA
  have ew : 1 + -1 * a * x = 1 + -(a * x) := by ring
  rw [ew, ex]
  have ev : c + d * x ^ 2 = c * (1 + -(a * x)) * (1 + a * x) := by
    linear_combination x ^ 2 * q2
  have t0 := L.pow.ne_zero _ _ hT
  have w0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined c j q5
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hV hV2
  obtain ⟨m6, g6⟩ := L.alg.add _ _ _ hU (L.dom_neg hU2)
  rw [L.pow_neg hU2, show p + -(n * 2⁻¹) = p + -1 * n * 2⁻¹ by ring] at g6
  rw [show p + -(n * 2⁻¹) = p + -1 * n * 2⁻¹ by ring] at m6
  have ej : (c + d * x ^ 2) ^ j = c ^ j * (1 + -(a * x)) ^ j * (1 + a * x) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := slope_of_product (u' := d * (2 * x ^ 1)) (v' := -1 * a) (w' := a) t0 w0 v0 ev (by
      linear_combination 2 * x * q2)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j w0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j q5
    rw [g1, g2, g3, g5, g6, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + -(a * x)) p = y1 at *
    generalize P.pow (1 + a * x) p = y2 at *
    generalize (1 + -(a * x)) ^ j = y3 at *
    generalize (1 + a * x) ^ j = y4 at *
    generalize c ^ j = y5 at *
    field_simp

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_holdsF (FunLaws.realWith E)⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_holdsF (FunLaws.complexWith E)⟩

end OSR.Rubi.S7_3_6
