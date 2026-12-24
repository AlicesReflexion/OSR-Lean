module

public import OSR.Rubi.C1.S1_1_3_1.StatedLocallyConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.3.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule52_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule52.conditions rule52.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2"))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule52.conditions F' rule52.result rule52.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule52] at hc hF hz ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p at
      *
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

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real := by
  refine ⟨by simp [Supported, rule52.heads], fun E _ => rule52_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule52] at hc hx ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p at
      *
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

theorem rule52_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule52.conditions rule52.body rule52.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule52] at hc'
  simp only [rule52, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rule52] at hv ⊢
      have h1 : (PowerExt.complexWith E).powDefined v (env "n") := by grind
      have h2 := (Laws.complexWith E).dom_two_mul h1
      exact h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule52.heads]) rule52_cut (.inl rfl)
    fun E => rule52_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule52]))

theorem rule27_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule27.conditions rule27.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule27.conditions F' rule27.result rule27.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule27] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 4)) = (a) * ((1 + ((b * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 4)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (x) ^ 4))) 2 := by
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
  have h5 : I.root ((1 + ((b * (x) ^ 4) * (a)⁻¹))) 2 * (I.root ((a + (b * (x) ^ 4))) 2)⁻¹ *
      (I.root ((1 + ((b * (x) ^ 4) * (a)⁻¹))) 2)⁻¹ = (I.root ((a + (b * (x) ^ 4))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * (4 * x ^ 3 * 1))) (v' := ((b * (4 * x ^ 3 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (1) * h5

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real := by
  refine ⟨by simp [Supported, rule27.heads], fun E _ => rule27_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule27] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule27] at h
      exact h)
  generalize env "a" = a, env "b" = b at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * (x) ^ 4)) = (a) * ((1 + ((b * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (b * (x) ^ 4)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule27_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule27.conditions rule27.body rule27.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule27] at hc'
  simp only [rule27, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule27] at hv ⊢
      grind,
      (((varies_fourth t).const_mul (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rule27] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule27] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule27.heads]) rule27_cut (.inl rfl)
    fun E => rule27_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule27]))

theorem listRule1_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule1.conditions listRule1.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule1.conditions F' listRule1.result listRule1.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule1] at hc hF hz ⊢
  generalize env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    simp only [w2, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((b * P.pow (x) (n))) (p) (P.pow ((b * P.pow (x) (n))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    simp only [w2, w4, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x ((n * p)) = y1 at *
    generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule1_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule1.conditions listRule1.body listRule1.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule1] at hc'
  simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule1] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule1]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule1_v2fractional_complex : CRule.HoldsFX listRule1.heads listRule1 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule1.heads]) listRule1_cut (.inl rfl)
    fun E => listRule1_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule1]))

theorem rule30_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule30.conditions rule30.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow
        (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))) (.int (-1))))),
        (.app2 .mul (.int 3) (.pow (.int 4) (.int (-1))))), ((.var "x"), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule30.conditions F' rule30.result rule30.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule30] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨q1, q2, q3⟩ := hc
  have x0 : x ≠ 0 := by first | grind | exact L.pow.ne_zero _ (0) (by grind)
  have dv00 : P.powDefined ((1 + (a * ((b * (x) ^ 4))⁻¹))) ((3 * (4)⁻¹)) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (a * ((b * (x) ^ 4))⁻¹))) ((3 * (4)⁻¹))
      (P.pow ((1 + (a * ((b * (x) ^ 4))⁻¹))) ((3 * (4)⁻¹))) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have e0 : (a + (b * (x) ^ 4)) = (b) * x ^ 4 * ((1 + (a * ((b * (x) ^ 4))⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have hu00 : P.powDefined ((a + (b * (x) ^ 4))) ((3 * (4)⁻¹)) := by
    have nq := not_integer (x := ((3 * (4)⁻¹) : 𝕜)) 3 4 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or 𝕜 _ I P
    grind
  have u00 : PowerValue P ((a + (b * (x) ^ 4))) ((3 * (4)⁻¹))
      (P.pow ((a + (b * (x) ^ 4))) ((3 * (4)⁻¹))) := ⟨by grind, rfl⟩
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
  · first | ring1 | linear_combination (((-3) * (4)⁻¹)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (1 + (a * ((b * (x) ^ 4))⁻¹)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b ((3 * (4)⁻¹)) = yv0 at *
    generalize P.pow u0b ((3 * (4)⁻¹)) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real := by
  refine ⟨by simp [Supported, rule30.heads], fun E _ => ⟨excludedIsolated_var, rule30_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [val] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule30] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((3 * (4)⁻¹) : ℝ) = j) ∨ 0 < env "b" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule30] at h
      exact h)
  generalize env "a" = a, env "b" = b at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * (x) ^ 4)) = ((b) * x ^ 4) * ((1 + (a * ((b * (x) ^ 4))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (by
    have nq := not_integer (x := ((3 * (4)⁻¹) : ℝ)) 3 4 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or ℝ _ (Interp.real.withExt E) (PowerExt.realWith E)
    grind) (hk0.imp id fun h => mul_pos h (by positivity)) e0
  · exact .inr ⟨x0, 0, by simp⟩

theorem rule30_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule30.conditions rule30.body rule30.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule30] at hc'
  simp only [rule30, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨(hF.and (eventually_ne_nhds t0)).mono fun v hv => by
      obtain ⟨hv, v0⟩ := hv
      slope_values [rule30] at hv ⊢
      grind,
      (((((varies_fourth t).const_mul (c := (env "b")) (by grind)).inv
        ((eventually_ne_nhds t0).mono fun v hv => by
      have v0 : v ≠ 0 := hv
      first
        | exact mul_ne_zero (by grind) v0
        | exact mul_ne_zero (by grind) (pow_ne_zero _ v0)
        | exact pow_ne_zero _ v0
        | exact v0)).const_mul (c := (env "a")) (by grind)).const_add (1)).congr fun v => by
      slope_values [rule30]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule30.heads]) rule30_cut (.inr rfl)
    fun E => rule30_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule30]))

end OSR.Rubi.S1_1_3_1
