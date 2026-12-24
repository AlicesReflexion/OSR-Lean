module

public import OSR.Rubi.C1.S1_1_3_2.StatedLocallyConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.3.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule23_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule23.conditions rule23.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow
        (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))),
        (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1))))), ((.var "x"), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule23.conditions F' rule23.result rule23.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨hz, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  obtain ⟨h1, h2⟩ := hF
  have d1 : P.powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    h1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have d2 := hz
  have s : ∀ {u : 𝕜}, P.powDefined u (5 * 4⁻¹) → P.powDefined u (1 * 4⁻¹) ∧
      P.pow u (5 * 4⁻¹) = P.pow u (1 * 4⁻¹) * u := fun {u} h => by
    have e2 : (5 : 𝕜) * 4⁻¹ = 1 * 4⁻¹ + 1 := by norm_num
    rw [e2] at h ⊢
    exact ⟨L.dom_add_one.1 h, L.pow_add_one (L.pow.ne_zero _ _ h)⟩
  have u0 := L.pow.ne_zero _ _ d1
  have v0 := L.pow.ne_zero _ _ d2
  have h3 := L.alg.ne_zero _ _ d2
  obtain ⟨d3, e3⟩ := s d1
  obtain ⟨d4, e4⟩ := s d2
  have h4 := L.alg.ne_zero _ _ d3
  have h5 := L.alg.ne_zero _ _ d4
  have b0 : b ≠ 0 := by grind
  have e : a + b * x ^ 4 = b * x ^ 4 * (1 + a * (b * x ^ 4)⁻¹) := by field_simp; ring
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination 1 * 4⁻¹ * inverse_binomial_slope_four x0 b0 u0
  · rw [e3, e4]
    generalize P.pow (1 + a * (b * x ^ 4)⁻¹) (1 * 4⁻¹) = X1 at *
    generalize P.pow (a + b * x ^ 4) (1 * 4⁻¹) = X2 at *
    generalize 1 + a * (b * x ^ 4)⁻¹ = X3 at *
    rw [e]
    field_simp

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real := by
  refine ⟨by simp [Supported, rule23.heads], fun E _ => ⟨excludedIsolated_var, rule23_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [val] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule23] at hc hx ⊢
  have b0 : 0 < env "b" := by
    have h := positive_of_defined hc.1
    slope_values [rule23] at h
    exact h
  generalize env "a" = a, env "b" = b at *
  have hT : (PowerExt.realWith E).powDefined (a + b * x ^ 4) (5 * 4⁻¹) :=
    hx.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 5 (by decide)
      ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 4 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + a * (b * x ^ 4)⁻¹ := by
    rw [show 1 + a * (b * x ^ 4)⁻¹ = (a + b * x ^ 4) * (b * x ^ 4)⁻¹ by field_simp; ring]
    positivity
  exact ⟨.inl h3, .inr ⟨x0, 0, by simp⟩⟩

theorem rule23_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule23.conditions rule23.body rule23.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23] at hc'
  simp only [rule23, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule23]
      simp_all)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23.heads]) rule23_cut (.inr rfl)
    fun E => rule23_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule23]))

theorem rule106_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule106.conditions rule106.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2"))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule106.conditions F' rule106.result rule106.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule106] at hc hF hz ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "m" = m,
      env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 := L.pow_sub_one (p := (2 * n)) x0
  have h1 : P.powDefined (a1 + (b1 * P.pow (x) (n))) p := by grind
  have h2 : P.powDefined (a2 + (b2 * P.pow (x) (n))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * P.pow (x) ((2 * n)))) =
      (a1 + (b1 * P.pow (x) (n))) * (a2 + (b2 * P.pow (x) (n))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (b1 * (n * P.pow x (n + -1))))
      (v' := (b2 * (n * P.pow x (n + -1))))
    (z' := ((b1 * b2) * ((2 * n) * P.pow x ((2 * n) + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule106_v2fractional_real : CRule.HoldsFX rule106.heads rule106 .real := by
  refine ⟨by simp [Supported, rule106.heads], fun E _ => rule106_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule106] at hc hx ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "c" = c, env "m" = m,
      env "n" = n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  have hx : (PowerExt.realWith E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 := L.pow_sub_one (p := (2 * n)) x0
  have h1 : (PowerExt.realWith E).powDefined (a1 + (b1 * (PowerExt.realWith E).pow (x) (n))) p := by
      grind
  have h2 : (PowerExt.realWith E).powDefined (a2 + (b2 * (PowerExt.realWith E).pow (x) (n))) p := by
      grind
  have e0 : ((a1 * a2) + ((b1 * b2) * (PowerExt.realWith E).pow (x) ((2 * n)))) =
      (a1 + (b1 * (PowerExt.realWith E).pow (x) (n))) * (a2 +
        (b2 * (PowerExt.realWith E).pow (x) (n))) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule106_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule106.conditions rule106.body rule106.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule106] at hc'
  simp only [rule106, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rule106] at hv ⊢
      have h1 : (PowerExt.complexWith E).powDefined v (env "n") := by grind
      have h2 := (Laws.complexWith E).dom_two_mul h1
      exact h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule106_v2fractional_complex : CRule.HoldsFX rule106.heads rule106 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule106.heads]) rule106_cut (.inl rfl)
    fun E => rule106_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule106]))

theorem rule56_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule56.conditions rule56.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow
        (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))),
        (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule56.conditions F' rule56.result rule56.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule56] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨q1, q2, q3⟩ := hc
  have x0 : x ≠ 0 := by first | grind | exact L.pow.ne_zero _ (0) (by grind)
  have dv00 : P.powDefined ((1 + (a * ((b * (x) ^ 4))⁻¹))) ((1 * (4)⁻¹)) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (a * ((b * (x) ^ 4))⁻¹))) ((1 * (4)⁻¹))
      (P.pow ((1 + (a * ((b * (x) ^ 4))⁻¹))) ((1 * (4)⁻¹))) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have e0 : (a + (b * (x) ^ 4)) = (b) * x ^ 4 * ((1 + (a * ((b * (x) ^ 4))⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have hu00 : P.powDefined ((a + (b * (x) ^ 4))) ((1 * (4)⁻¹)) := by
    have nq := not_integer (x := ((1 * (4)⁻¹) : 𝕜)) 1 4 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or 𝕜 _ I P
    grind
  have u00 : PowerValue P ((a + (b * (x) ^ 4))) ((1 * (4)⁻¹))
      (P.pow ((a + (b * (x) ^ 4))) ((1 * (4)⁻¹))) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d2 := u00.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((b * (4 * x ^ 3 * 1))) * ((a + (b * (x) ^ 4)))⁻¹ = (4) * x⁻¹ +
      ((a * ((-1) * ((b * (x) ^ 4)) ^ (-2 : ℤ) * (b * (4 * x ^ 3 * 1))))) *
      ((1 + (a * ((b * (x) ^ 4))⁻¹)))⁻¹ := slope_monomial u0n v00n x0 (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (4)⁻¹)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (a * ((b * (x) ^ 4))⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b ((1 * (4)⁻¹)) = yv0 at *
    generalize P.pow u0b ((1 * (4)⁻¹)) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule56_v2fractional_real : CRule.HoldsFX rule56.heads rule56 .real := by
  refine ⟨by simp [Supported, rule56.heads], fun E _ => rule56_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule56] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((1 * (4)⁻¹) : ℝ) = j) ∨ 0 < env "b" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule56] at h
      exact h)
  generalize env "a" = a, env "b" = b at *
  obtain ⟨q1, q2, q3⟩ := hc
  have x0 : x ≠ 0 := by
    first
      | assumption
      | grind
  have e0 : (a + (b * (x) ^ 4)) = ((b) * x ^ 4) * ((1 + (a * ((b * (x) ^ 4))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by
    have nq := not_integer (x := ((1 * (4)⁻¹) : ℝ)) 1 4 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or ℝ _ (Interp.real.withExt E) (PowerExt.realWith E)
    grind) (hk0.imp id fun h => mul_pos h (by positivity)) e0

theorem rule56_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule56.conditions rule56.body rule56.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule56] at hc'
  simp only [rule56, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨(hF.and (eventually_ne_nhds t0)).mono fun v hv => by
      obtain ⟨hv, v0⟩ := hv
      slope_values [rule56] at hv ⊢
      grind,
      (((((varies_fourth t).const_mul (c := (env "b")) (by grind)).inv
        ((eventually_ne_nhds t0).mono fun v hv => by
      have v0 : v ≠ 0 := hv
      first
        | exact mul_ne_zero (by grind) v0
        | exact mul_ne_zero (by grind) (pow_ne_zero _ v0)
        | exact pow_ne_zero _ v0
        | exact v0)).const_mul (c := (env "a")) (by grind)).const_add (1)).congr fun v => by
      slope_values [rule56]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule56.heads]) rule56_cut (.inl rfl)
    fun E => rule56_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule56]))

end OSR.Rubi.S1_1_3_2
