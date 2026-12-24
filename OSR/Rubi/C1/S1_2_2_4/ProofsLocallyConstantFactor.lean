module

public import OSR.Rubi.C1.S1_2_2_4.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.2.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule101_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule101.conditions rule101.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add
        (.app2 .add (.var "c") (.app2 .mul (.var "b") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))) (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule101.conditions F' rule101.result rule101.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule101] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.dom_sub_ofNat (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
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
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + b * (x ^ 2)⁻¹ + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rule101_v2fractional_real : CRule.HoldsFX rule101.heads rule101 .real := by
  refine ⟨by simp [Supported, rule101.heads], fun E _ => rule101_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule101] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have x0 := L.pow.ne_zero _ _ hx.1
  replace hx := hx.2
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
  exact ⟨.inl u2, .inl v2⟩

theorem rule101_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule101.conditions rule101.body rule101.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule101] at hc'
  simp only [rule101, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule101]
      simp_all)
  · exact ⟨((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule101]
      simp_all), (varies_inv_quadratic (a := env "a") (b := env "b") (env "c") t0
      (by simp_all)).congr fun v => by
      slope_values [rule101]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule101_v2fractional_complex : CRule.HoldsFX rule101.heads rule101 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule101.heads]) rule101_cut (.inl rfl)
    fun E => rule101_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule101]))

theorem rule102_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule102.conditions rule102.body F'
      [((.app2 .add (.var "e") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2))
        (.int (-1))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c")
        (.app2 .mul (.var "a") (.pow (.pow (.var "x") (.int 4)) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule102.conditions F' rule102.result rule102.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule102] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hz1, hz2⟩ := hz
  have x0 := L.pow.ne_zero _ _ hF.1
  have x3 := (L.dom_sub_ofNat (p := m) 3).2 hF.1
  have x4 : P.pow x (m + -1 * 3) = P.pow x m / x ^ 3 := by
    have := L.pow_sub_ofNat (p := m) x0 3
    rw [show m + -1 * 3 = m + -3 by ring, div_eq_mul_inv]
    exact this
  obtain ⟨-, hF⟩ := hF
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
  · rw [x4]
    generalize I.root (e + d * (x ^ 2)⁻¹) 2 = X1 at *
    generalize I.root (c + a * (x ^ 4)⁻¹) 2 = X2 at *
    field_simp

theorem rule102_v2fractional_real : CRule.HoldsFX rule102.heads rule102 .real := by
  refine ⟨by simp [Supported, rule102.heads], fun E _ => rule102_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule102] at hc hx ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  have x0 := L.pow.ne_zero _ _ hx.1
  replace hx := hx.2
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
  exact ⟨.inl u2, .inl v2⟩

theorem rule102_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule102.conditions rule102.body rule102.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule102] at hc'
  simp only [rule102, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule102]
      simp_all)
  · exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule102]
      simp_all)

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule102_v2fractional_complex : CRule.HoldsFX rule102.heads rule102 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule102.heads]) rule102_cut (.inl rfl)
    fun E => rule102_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule102]))

end OSR.Rubi.S1_2_2_4
