module

public import OSR.Rubi.C1.S1_2_2_3.StatedLocallyConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule104_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule104.conditions rule104.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add
        (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))) (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule104.conditions F' rule104.result rule104.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule104] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz1, hz2, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.of_root_ne h1 (left_ne_zero_of_mul h3)
  have v0 := L.of_root_ne h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := inverse_square_slope x0 u0
  obtain ⟨n2, l2⟩ := inverse_quartic_slope x0 v0
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rule104_v2fractional_real : CRule.HoldsFX rule104.heads rule104 .real := by
  refine ⟨by simp [Supported, rule104.heads], fun E _ =>
      ⟨excludedIsolated_var, rule104_holdsF (Laws.realWith E)
    (bases_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [val] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule104] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have u0 := L.of_root_ne h1 (left_ne_zero_of_mul h3)
  have v0 := L.of_root_ne h2 (right_ne_zero_of_mul h3)
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + b * x ^ 2 + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ := by
    rw [show c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ = (a + b * x ^ 2 + c * x ^ 4) * (x ^ 4)⁻¹ by
      field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl u2, .inl v2, .inr ⟨x0, 0, by simp⟩⟩

theorem rule104_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule104.conditions rule104.body rule104.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule104] at hc'
  simp only [rule104, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule104]
      simp_all)
  · exact ⟨((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule104]
      simp_all), (varies_inv_quadratic (a := env "a") (b := env "b") (env "c") t0
      (by simp_all)).congr fun v => by
      slope_values [rule104]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule104.heads]) rule104_cut (.inr rfl)
    fun E => rule104_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule104]))

theorem rule105_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule105.conditions rule105.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule105.conditions F' rule105.result rule105.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule105] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz1, hz2, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have u0 := L.of_root_ne h1 (left_ne_zero_of_mul h3)
  have v0 := L.of_root_ne h2 (right_ne_zero_of_mul h3)
  obtain ⟨n1, l1⟩ := inverse_square_slope x0 u0
  obtain ⟨n2, l2⟩ := inverse_quartic_slope (a := a) (b := 0) (c := c) x0 (by simpa using v0)
  simp only [zero_mul, add_zero, zero_add] at n2 l2
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 + 2⁻¹ * l2
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rule105_v2fractional_real : CRule.HoldsFX rule105.heads rule105 .real := by
  refine ⟨by simp [Supported, rule105.heads], fun E _ =>
      ⟨excludedIsolated_var, rule105_holdsF (Laws.realWith E)
    (bases_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [val] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule105] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have u0 := L.of_root_ne h1 (left_ne_zero_of_mul h3)
  have v0 := L.of_root_ne h2 (right_ne_zero_of_mul h3)
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + a * (x ^ 4)⁻¹ := by
    rw [show c + a * (x ^ 4)⁻¹ = (a + c * x ^ 4) * (x ^ 4)⁻¹ by field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl u2, .inl v2, .inr ⟨x0, 0, by simp⟩⟩

theorem rule105_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule105.conditions rule105.body rule105.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule105] at hc'
  simp only [rule105, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule105]
      simp_all)
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule105]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule105_v2fractional_complex : CRule.HoldsFX rule105.heads rule105 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule105.heads]) rule105_cut (.inr rfl)
    fun E => rule105_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule105]))

theorem rule108_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (N : NearLaws I P) {F' : Expr}
    (hB : Bases I P rule108.conditions rule108.body F'
      [((.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "b")
        (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.app2 .mul (.var "a")
        (.pow (.pow (.var "x") (.int 4)) (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule108.conditions F' rule108.result rule108.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule108] at hc hF hz ⊢
  have hu : env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "b" * y ^ 2 + env "c" * y ^ 4)
      (env "b" * (2 * x) + env "c" * (4 * x ^ 3)) x ?_
      (hN.mono fun v hv => by slope_values [rule108] at hv; exact hv.1) fun h0 h1 => hc.1 ?_
    · exact ((((hasStrictDerivAt_id x).pow 2).const_mul (env "b")).const_add (env "a")).add
        (((hasStrictDerivAt_id x).pow 4).const_mul (env "c")) |>.congr_deriv (by simp)
    · have h2 : env "b" + 2 * env "c" * x ^ 2 = 0 :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero x0) (by linear_combination h1)
      linear_combination (env "b" + 2 * env "c" * x ^ 2) * h2 - 4 * env "c" * h0
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz2, hz1, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  have v0 := hu.resolve_right x0
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨h2, h1, h3⟩ := hF
  have u0 := L.of_root_ne h1 h3
  have v1 := L.root_ne h2 v0
  obtain ⟨n1, l1⟩ := inverse_square_slope x0 u0
  obtain ⟨n2, l2⟩ := inverse_quartic_slope x0 v0
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 - 2⁻¹ * l2
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rule108_v2fractional_real : CRule.HoldsFX rule108.heads rule108 .real := by
  refine ⟨by simp [Supported, rule108.heads], fun E _ =>
      ⟨excludedIsolated_var, rule108_holdsF (Laws.realWith E) (.realWith E)
    (bases_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [val] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule108] at hc hx ⊢
  have N := NearLaws.realWith E
  have hu : env "a" + env "b" * x ^ 2 + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "b" * y ^ 2 + env "c" * y ^ 4)
      (env "b" * (2 * x) + env "c" * (4 * x ^ 3)) x ?_
      (hF.mono fun v hv => by slope_values [rule108] at hv; exact hv.1) fun h0 h1 => hc.1 ?_
    · exact ((((hasStrictDerivAt_id x).pow 2).const_mul (env "b")).const_add (env "a")).add
        (((hasStrictDerivAt_id x).pow 4).const_mul (env "c")) |>.congr_deriv (by simp)
    · have h2 : env "b" + 2 * env "c" * x ^ 2 = 0 :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero x0) (by linear_combination h1)
      linear_combination (env "b" + 2 * env "c" * x ^ 2) * h2 - 4 * env "c" * h0
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨h2, h1, h3⟩ := hx
  have u0 := L.of_root_ne h1 h3
  have v0 := hu.resolve_right x0
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + b * x ^ 2 + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ := by
    rw [show c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹ = (a + b * x ^ 2 + c * x ^ 4) * (x ^ 4)⁻¹ by
      field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl v2, .inl u2, .inr ⟨x0, 0, by simp⟩⟩

theorem rule108_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule108.conditions rule108.body rule108.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule108] at hc'
  simp only [rule108, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule108]
      simp_all), (varies_inv_quadratic (a := env "a") (b := env "b") (env "c") t0
      (by simp_all)).congr fun v => by
      slope_values [rule108]⟩
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule108]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule108_v2fractional_complex : CRule.HoldsFX rule108.heads rule108 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule108.heads]) rule108_cut (.inr rfl)
    fun E => rule108_holdsF (Laws.complexWith E) (.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule108]))

theorem rule109_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (N : NearLaws I P) {F' : Expr}
    (hB : Bases I P rule109.conditions rule109.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "e")
        (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))),
        (.pow (.int 2) (.int (-1)))), ((.var "x"), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule109.conditions F' rule109.result rule109.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule109] at hc hF hz ⊢
  have hu : env "a" + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "c" * y ^ 4)
      (env "c" * (4 * x ^ 3)) x ?_
      (hN.mono fun v hv => by slope_values [rule109] at hv; exact hv.1) fun _ => ?_
    · simpa using ((hasStrictDerivAt_pow 4 x).const_mul (env "c")).const_add (env "a")
    · exact mul_ne_zero hc.2.2.1 (mul_ne_zero (by norm_num) (pow_ne_zero 3 x0))
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hz2, hz1, x1⟩ := hz
  have x0 := L.pow.ne_zero _ _ x1
  have v0 := hu.resolve_right x0
  have key : ∀ {v : 𝕜}, P.powDefined v 2⁻¹ → I.rootDefined v 2 ∧ I.root v 2 ≠ 0 := fun {v} h => by
    have := L.root_of_half _ _ 1 h (by push_cast; norm_num)
    exact ⟨this, L.root_ne this (L.pow.ne_zero _ _ h)⟩
  obtain ⟨r1, r2⟩ := key hz1
  obtain ⟨r3, r4⟩ := key hz2
  obtain ⟨h2, h1, h3⟩ := hF
  have u0 := L.of_root_ne h1 h3
  have v1 := L.root_ne h2 v0
  obtain ⟨n1, l1⟩ := inverse_square_slope x0 u0
  obtain ⟨n2, l2⟩ := inverse_quartic_slope (a := a) (b := 0) (c := c) x0 (by simpa using v0)
  simp only [zero_mul, add_zero, zero_add] at n2 l2
  have y2 := pow_ne_zero 2 x0
  have y4 := pow_ne_zero 4 x0
  have y3 := pow_ne_zero 3 x0
  refine ⟨by clear l1 l2 hc hB; simp_all, by clear l1 l2 hc hB; simp_all, ?_, ?_⟩
  · linear_combination 2⁻¹ * l1 - 2⁻¹ * l2
  · generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rule109_v2fractional_real : CRule.HoldsFX rule109.heads rule109 .real := by
  refine ⟨by simp [Supported, rule109.heads], fun E _ =>
      ⟨excludedIsolated_var, rule109_holdsF (Laws.realWith E) (.realWith E)
    (bases_real E _ _ [.var "x"] _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  have x0 : x ≠ 0 := by simpa [val] using hp _ (List.mem_singleton_self _)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule109] at hc hx ⊢
  have N := NearLaws.realWith E
  have hu : env "a" + env "c" * x ^ 4 ≠ 0 ∨ x = 0 := by
    refine or_iff_not_imp_right.2 fun x0 => N.radicand
      (fun y => env "a" + env "c" * y ^ 4)
      (env "c" * (4 * x ^ 3)) x ?_
      (hF.mono fun v hv => by slope_values [rule109] at hv; exact hv.1) fun _ => ?_
    · simpa using ((hasStrictDerivAt_pow 4 x).const_mul (env "c")).const_add (env "a")
    · exact mul_ne_zero hc.2.2.1 (mul_ne_zero (by norm_num) (pow_ne_zero 3 x0))
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨h2, h1, h3⟩ := hx
  have u0 := L.of_root_ne h1 h3
  have v0 := hu.resolve_right x0
  have u1 : 0 < d + e * x ^ 2 := lt_of_le_of_ne h1.2 (Ne.symm u0)
  have v1 : 0 < a + c * x ^ 4 := lt_of_le_of_ne h2.2 (Ne.symm v0)
  have u2 : 0 < e + d * (x ^ 2)⁻¹ := by
    rw [show e + d * (x ^ 2)⁻¹ = (d + e * x ^ 2) * (x ^ 2)⁻¹ by field_simp; ring]
    positivity
  have v2 : 0 < c + a * (x ^ 4)⁻¹ := by
    rw [show c + a * (x ^ 4)⁻¹ = (a + c * x ^ 4) * (x ^ 4)⁻¹ by field_simp; ring]
    exact mul_pos v1 (by positivity)
  exact ⟨.inl v2, .inl u2, .inr ⟨x0, 0, by simp⟩⟩

theorem rule109_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule109.conditions rule109.body rule109.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule109] at hc'
  simp only [rule109, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule109]
      simp_all)
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule109]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule109_v2fractional_complex : CRule.HoldsFX rule109.heads rule109 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule109.heads]) rule109_cut (.inr rfl)
    fun E => rule109_holdsF (Laws.complexWith E) (.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule109]))

theorem listRule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule6.conditions listRule6.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule6.conditions F' listRule6.result listRule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule6] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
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
  have e0 : (c) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (c * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule6.conditions listRule6.body listRule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule6] at hc'
  simp only [listRule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule6] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [listRule6]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule6_v2fractional_complex : CRule.HoldsFX listRule6.heads listRule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule6.heads]) listRule6_cut (.inl rfl)
    fun E => listRule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule6]))

theorem listRule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule9.conditions listRule9.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule9.conditions F' listRule9.result listRule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule9] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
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
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (1) *
      (((d + (e * (x) ^ 2))) * (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (v' := (e * (2 * x ^ 1 * 1))) (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule9_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule9.conditions listRule9.body listRule9.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule9] at hc'
  simp only [listRule9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule9] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule9]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule9] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule9]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule9_v2fractional_complex : CRule.HoldsFX listRule9.heads listRule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule9.heads]) listRule9_cut (.inl rfl)
    fun E => listRule9_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule9]))

theorem listRule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule10.conditions listRule10.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule10.conditions F' listRule10.result listRule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule10] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain ⟨hz0, hz1⟩ := hz
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * (x) ^ 4)) p := by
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
  have e0 : (a + (c * (x) ^ 4)) = (1) * (((d + (e * (x) ^ 2))) *
      (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * (x) ^ 2)) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.product_under (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := product_slope_under (u' := (c * (4 * x ^ 3 * 1))) (v' := (e * (2 * x ^ 1 * 1)))
      (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule10.conditions listRule10.body listRule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule10] at hc'
  simp only [listRule10, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule10] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule10]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule10] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule10]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule10_v2fractional_complex : CRule.HoldsFX listRule10.heads listRule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule10.heads]) listRule10_cut
      (.inl rfl)
    fun E => listRule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule10]))

theorem listRule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule5.conditions listRule5.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule5.conditions F' listRule5.result listRule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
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
  have e0 : (e ^ 2 * c⁻¹) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((d + (e * (x) ^ 2))) ^ 2 := by
      grind
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p *
      (P.pow ((d + (e * (x) ^ 2))) (2 * p))⁻¹ * P.pow ((d + (e * (x) ^ 2))) (2 * p) = P.pow
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := square_slope (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (e * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) ((2 * p)) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule5.conditions listRule5.body listRule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule5] at hc'
  simp only [listRule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule5] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule5]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule5_v2fractional_complex : CRule.HoldsFX listRule5.heads listRule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule5.heads]) listRule5_cut (.inl rfl)
    fun E => listRule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule5]))

theorem rule86_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule86.conditions rule86.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule86.conditions F' rule86.result rule86.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule86] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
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
  · first
      | linear_combination (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((d + (e * (x) ^ 2)))⁻¹ * h5)

theorem rule86_v2fractional_real : CRule.HoldsFX rule86.heads rule86 .real := by
  refine ⟨by simp [Supported, rule86.heads], fun E _ => rule86_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule86] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule86] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule86_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule86.conditions rule86.body rule86.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule86] at hc'
  simp only [rule86, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule86] at hv ⊢
      try grind,
      (((varies_fourth t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rule86] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule86] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule86_v2fractional_complex : CRule.HoldsFX rule86.heads rule86 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule86.heads]) rule86_cut (.inl rfl)
    fun E => rule86_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule86]))

theorem listRule27_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule27.conditions listRule27.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule27.conditions F' listRule27.result listRule27.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule27] at hc hF hz ⊢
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

theorem listRule27_v2fractional_real : CRule.HoldsFX listRule27.heads listRule27 .real := by
  refine ⟨by simp [Supported, listRule27.heads], fun E _ => listRule27_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule27] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q2
      slope_values [listRule27] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 4)) = (a) * ((1 + ((c * (x) ^ 4) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (a + (c * (x) ^ 4)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem listRule27_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule27.conditions listRule27.body listRule27.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule27] at hc'
  simp only [listRule27, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule27] at hv ⊢
      try grind,
      (((varies_fourth t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [listRule27] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [listRule27] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule27_v2fractional_complex : CRule.HoldsFX listRule27.heads listRule27 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule27.heads]) listRule27_cut
      (.inl rfl)
    fun E => listRule27_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule27]))

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule4.conditions rule4.body F'
      [((.var "x"), (.app2 .mul (.int 2) (.var "p"))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule4.conditions F' rule4.result rule4.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule4] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1⟩ := hc
  subst hj1
  have a0 : PowerValue P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerValue.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d2 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d3, w3⟩ := (v00.add L ((PowerValue.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d4 := v00.1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by
    try simp only [w1]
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
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := slope_monomial u0n v00n x0
      (by
    try simp only [w1]
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [w1, w3, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule4_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule4.conditions rule4.body rule4.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule4] at hc'
  simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule4] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule4]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule4] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rule4]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule4.heads]) rule4_cut (.inl rfl)
    fun E => rule4_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule4]))

theorem rule103_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule103.conditions rule103.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule103.conditions F' rule103.result rule103.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule103] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have e1 : 1 + e * d⁻¹ * x ^ 2 = (d + e * x ^ 2) * d⁻¹ := by
    field_simp
  have e2 : 1 + b * a⁻¹ * x ^ 2 + c * a⁻¹ * x ^ 4 = (a + b * x ^ 2 + c * x ^ 4) * a⁻¹ := by
    field_simp
  rw [e1, e2] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have n1 := L.root_ne r1 (L.pow.ne_zero _ _ h1)
  have n2 := L.root_ne r2 (L.pow.ne_zero _ _ h2)
  have t1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have t2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)
  have r3 : I.rootDefined (d + e * x ^ 2) 2 := by grind
  have r4 : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have n3 := L.root_ne r3 t1
  have n4 := L.root_ne r4 t2
  refine ⟨by grind, by grind, by ring, ?_⟩
  generalize I.root ((d + e * x ^ 2) * d⁻¹) 2 = y1 at *
  generalize I.root ((a + b * x ^ 2 + c * x ^ 4) * a⁻¹) 2 = y2 at *
  generalize I.root (d + e * x ^ 2) 2 = y3 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = y4 at *
  field_simp

theorem rule103_v2fractional_real : CRule.HoldsFX rule103.heads rule103 .real := by
  refine ⟨by simp [Supported, rule103.heads], fun E _ => rule103_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule103] at hc hx ⊢
  have x0 : 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    have h := positive_of_defined q2
    slope_values [rule103] at h
    exact h
  have x1 : 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    have h := positive_of_defined q3
    slope_values [rule103] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have r1 : (Interp.real.withExt E).rootDefined (d + e * x ^ 2) 2 := by grind
  have r2 : (Interp.real.withExt E).rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have t1 : d + e * x ^ 2 ≠ 0 := by
    intro h
    have k := (L.root_sq _ r1).trans h
    exact (show _ ≠ (0 : ℝ) from left_ne_zero_of_mul hx.2) (pow_eq_zero_iff two_ne_zero |>.1 k)
  have t2 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
    intro h
    have k := (L.root_sq _ r2).trans h
    exact (show _ ≠ (0 : ℝ) from right_ne_zero_of_mul hx.2) (pow_eq_zero_iff two_ne_zero |>.1 k)
  exact ⟨defined_of_mul_or (L.root_pow _ 2⁻¹ r1 t1) (.inr x1) (by field_simp),
    defined_of_mul_or (L.root_pow _ 2⁻¹ r2 t2) (.inr x0) (by field_simp)⟩

theorem rule103_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule103.conditions rule103.body rule103.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule103] at hc'
  simp only [rule103, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule103] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((env "e") * ((env "d"))⁻¹)) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule103]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule103] at hv ⊢
      grind,
      ((varies_quadratic (b := (env "b") * (env "a")⁻¹) (c := (env "c") * (env "a")⁻¹) (Varies.sq t)
        (.of_forall fun v => ((hasDerivAt_pow 2 v).differentiableAt)) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rule103]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule103.heads]) rule103_cut (.inl rfl)
    fun E => rule103_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule103]))

theorem rule107_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule107.conditions rule107.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.var "a") (.int (-1)))) (.pow (.var "x") (.int 2))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 4)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule107.conditions F' rule107.result rule107.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule107] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e1 : 1 + e * d⁻¹ * x ^ 2 = (d + e * x ^ 2) * d⁻¹ := by
    field_simp
  have e2 : 1 + b * a⁻¹ * x ^ 2 + c * a⁻¹ * x ^ 4 = (a + b * x ^ 2 + c * x ^ 4) * a⁻¹ := by
    field_simp
  rw [e1, e2] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have n1 := L.root_ne r1 (L.pow.ne_zero _ _ h1)
  have n2 := L.root_ne r2 (L.pow.ne_zero _ _ h2)
  have t1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have t2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h2)
  have r3 : I.rootDefined (d + e * x ^ 2) 2 := by grind
  have r4 : I.rootDefined (a + b * x ^ 2 + c * x ^ 4) 2 := by grind
  have n3 := L.root_ne r3 t1
  have n4 := L.root_ne r4 t2
  refine ⟨by grind, by grind, by ring, ?_⟩
  generalize I.root ((d + e * x ^ 2) * d⁻¹) 2 = y1 at *
  generalize I.root ((a + b * x ^ 2 + c * x ^ 4) * a⁻¹) 2 = y2 at *
  generalize I.root (d + e * x ^ 2) 2 = y3 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = y4 at *
  field_simp

theorem rule107_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule107.conditions rule107.body rule107.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule107] at hc'
  simp only [rule107, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule107] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((env "e") * ((env "d"))⁻¹)) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule107]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule107] at hv ⊢
      grind,
      ((varies_quadratic (b := (env "b") * (env "a")⁻¹) (c := (env "c") * (env "a")⁻¹) (Varies.sq t)
        (.of_forall fun v => ((hasDerivAt_pow 2 v).differentiableAt)) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rule107]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule107_v2fractional_complex : CRule.HoldsFX rule107.heads rule107 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule107.heads]) rule107_cut (.inl rfl)
    fun E => rule107_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule107]))

end OSR.Rubi.S1_2_2_3
