module

public import OSR.Rubi.C1.S1_1_2_1.Stated
public import OSR.Rubi.C1.S1_1_2_1.StatedLocallyConstantFactor
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PositiveFactor

@[expose] public section

/-!
# Rubi section 1.1.2.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule7_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule7.conditions rule7.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule7.conditions F' rule7.result rule7.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule7] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  have a0 : a ≠ 0 := by grind
  have d2 := hz
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hF.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  have s : ∀ {u : 𝕜}, P.powDefined u (5 * 4⁻¹) → P.powDefined u (1 * 4⁻¹) ∧
      P.pow u (5 * 4⁻¹) = P.pow u (1 * 4⁻¹) * u := fun {u} h => by
    have e2 : (5 : 𝕜) * 4⁻¹ = 1 * 4⁻¹ + 1 := by norm_num
    rw [e2] at h ⊢
    exact ⟨L.dom_add_one.1 h, L.pow_add_one (L.pow.ne_zero _ _ h)⟩
  obtain ⟨d3, e3⟩ := s d1
  obtain ⟨d4, e4⟩ := s d2
  have h4 := L.alg.ne_zero _ _ d3
  have h5 := L.alg.ne_zero _ _ d4
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [e3, e4]
  generalize P.pow (1 + b * x ^ 2 * a⁻¹) (1 * 4⁻¹) = X1 at *
  generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X2 at *
  generalize 1 + b * x ^ 2 * a⁻¹ = X3 at *
  rw [e]
  field_simp

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real := by
  refine ⟨by simp [Supported, rule7.heads], fun E _ => rule7_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule7] at hc hx ⊢
  have a0 : 0 < env "a" := by
    have h := positive_of_defined hc.1
    slope_values [rule7] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExt.realWith E).powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + b * x ^ 2 * a⁻¹ := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ by field_simp]
    positivity
  exact .inl h3

theorem rule7_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule7.conditions rule7.body rule7.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hc' := hc
  slope_values [rule7] at hc'
  exact ⟨hF.mono fun v hv => by
      slope_values [rule7] at hv ⊢
      grind,
      (varies_one_add_mul_sq_mul_inv hc'.2.1 hc'.2.2).congr fun v => by
      slope_values [rule7]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule7.heads]) rule7_cut (.inl rfl)
    fun E => rule7_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule7]))

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule21.conditions rule21.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule21.conditions F' rule21.result rule21.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule21] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  have a0 : a ≠ 0 := by grind
  have d2 := hz
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (1 * 4⁻¹) :=
    hF.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real := by
  refine ⟨by simp [Supported, rule21.heads], fun E _ => rule21_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule21] at hc hx ⊢
  have a0 : 0 < env "a" := by
    have h := positive_of_defined hc.1
    slope_values [rule21] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExt.realWith E).powDefined (a + b * x ^ 2) (1 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    not_quarter 1 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + b * x ^ 2 * a⁻¹ := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ by field_simp]
    positivity
  exact .inl h3

theorem rule21_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21.conditions rule21.body rule21.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hc' := hc
  slope_values [rule21] at hc'
  exact ⟨hF.mono fun v hv => by
      slope_values [rule21] at hv ⊢
      grind,
      (varies_one_add_mul_sq_mul_inv hc'.2.1 hc'.2.2).congr fun v => by
      slope_values [rule21]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21.heads]) rule21_cut (.inl rfl)
    fun E => rule21_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule21]))

theorem rule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule25.conditions rule25.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule25.conditions F' rule25.result rule25.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule25] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  have a0 : a ≠ 0 := by grind
  have d2 := hz
  have e : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by field_simp
  have d1 : P.powDefined (a + b * x ^ 2) (3 * 4⁻¹) :=
    hF.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule25_v2fractional_real : CRule.HoldsFX rule25.heads rule25 .real := by
  refine ⟨by simp [Supported, rule25.heads], fun E _ => rule25_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule25] at hc hx ⊢
  have a0 : 0 < env "a" := by
    have h := positive_of_defined hc.1
    slope_values [rule25] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExt.realWith E).powDefined (a + b * x ^ 2) (3 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    not_quarter 3 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + b * x ^ 2 * a⁻¹ := by
    rw [show 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ by field_simp]
    positivity
  exact .inl h3

theorem rule25_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule25.conditions rule25.body rule25.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  simp only [rule25, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hc' := hc
  slope_values [rule25] at hc'
  exact ⟨hF.mono fun v hv => by
      slope_values [rule25] at hv ⊢
      grind,
      (varies_one_add_mul_sq_mul_inv hc'.2.1 hc'.2.2).congr fun v => by
      slope_values [rule25]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule25.heads]) rule25_cut (.inl rfl)
    fun E => rule25_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule25]))

theorem rule1_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule1.conditions rule1.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule1.conditions F' rule1.result rule1.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule1] at hc hF hz ⊢
  generalize env "b" = b, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerValue.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d2 := a0.1
  have e0 : (b * (x) ^ 2) = (b) * x ^ 2 := by
    try simp only [w1]
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((b * (x) ^ 2)) (p) (P.pow ((b * (x) ^ 2)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c41 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w4 ⊢
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule1_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule1.conditions rule1.body rule1.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule1] at hc'
  simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule1] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule1]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule1.heads]) rule1_cut (.inl rfl)
    fun E => rule1_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule1]))

end OSR.Rubi.S1_1_2_1
