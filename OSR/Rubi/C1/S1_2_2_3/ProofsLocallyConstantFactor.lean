module

public import OSR.Rubi.C1.S1_2_2_3.StatedLocallyConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantBases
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

end OSR.Rubi.S1_2_2_3
