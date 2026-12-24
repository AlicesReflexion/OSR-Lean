module

public import OSR.Rubi.C1.S1_2_2_4.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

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

theorem listRule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule8.conditions listRule8.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule8.conditions F' listRule8.result listRule8.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule8] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p, env "q" = q at *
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
  · linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule8_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule8.conditions listRule8.body listRule8.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule8] at hc'
  simp only [listRule8, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule8] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [listRule8]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule8.heads]) listRule8_cut (.inl rfl)
    fun E => listRule8_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule8]))

theorem listRule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule13.conditions listRule13.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule13.conditions F' listRule13.result listRule13.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule13] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p, env "q" = q at *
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
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule13_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule13.conditions listRule13.body listRule13.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule13] at hc'
  simp only [listRule13, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule13] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule13]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule13] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule13]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule13_v2fractional_complex : CRule.HoldsFX listRule13.heads listRule13 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule13.heads]) listRule13_cut
      (.inl rfl)
    fun E => listRule13_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule13]))

theorem listRule14_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule14.conditions listRule14.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule14.conditions F' listRule14.result listRule14.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule14] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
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
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem listRule14_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule14.conditions listRule14.body listRule14.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule14] at hc'
  simp only [listRule14, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule14] at hv ⊢,
      (((Varies.sq t).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v =>
        by
      slope_values [listRule14]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule14] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule14]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule14_v2fractional_complex : CRule.HoldsFX listRule14.heads listRule14 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule14.heads]) listRule14_cut
      (.inl rfl)
    fun E => listRule14_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule14]))

theorem rule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule5.conditions rule5.body F'
      [((.app2 .mul (.var "f") (.var "x")), (.app2 .mul (.int 2) (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule5.conditions F' rule5.result rule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have e0 : (e * (x) ^ 2) = (e) * x ^ 2 := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((e * (x) ^ 2)) (q) (P.pow ((e * (x) ^ 2)) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d1 := u00.1
  obtain ⟨d2, w2⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (f * x) = (f) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerValue P ((f * x)) ((2 * q)) (P.pow ((f * x)) ((2 * q))) := ⟨by grind, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  obtain ⟨d4, w4⟩ := (((PowerValue.int L u1n j1).zpow L (-2)).add L u11).congr
      (b := (2 * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * q))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c51 := L.pow.int_defined (e) j1 (by simp_all)
  have c3p : P.pow (f) ((2 * ((j1 : ℤ) : 𝕜))) = ((f) ^ j1) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← L.pow.pow_int]; push_cast; ring_nf
  have c3pd := L.pow.int_defined (f) ((2) * j1) (by simp_all)
  push_cast at c3pd
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w2 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z11 := congrArg (· ^ j1) f1
    simp only [mul_zpow] at z11
    simp only [← hu1] at nu10 nu11 u1n w4 w5 ⊢
    try simp only [w2, w4, w5, c3p, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z11, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    try generalize P.pow u0b (q) = yv0 at *
    try generalize P.pow u1b (m) = yv1 at *
    try generalize P.pow u1b ((2 * q)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule5.conditions rule5.body rule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule5] at hc'
  simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule5] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "f")) (by
      have h := hF.self_of_nhds
      slope_values [rule5] at h
      exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _
        (show (PowerExt.complexWith E).powDefined ((env "f") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rule5]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule5.heads]) rule5_cut (.inl rfl)
    fun E => rule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule5]))

theorem rule6_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule6.conditions rule6.body F'
      [((.app2 .mul (.var "f") (.var "x")), (.app2 .mul (.int 2) (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule6.conditions F' rule6.result rule6.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule6] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have e0 : (e * (x) ^ 2) = (e) * x ^ 2 := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((e * (x) ^ 2)) (q) (P.pow ((e * (x) ^ 2)) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d1 := u00.1
  obtain ⟨d2, w2⟩ := (u00.add L ((PowerValue.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (f * x) = (f) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerValue P ((f * x)) ((2 * q)) (P.pow ((f * x)) ((2 * q))) := ⟨by grind, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  obtain ⟨d4, w4⟩ := (((PowerValue.int L u1n j1).zpow L (-2)).add L u11).congr
      (b := (2 * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * q))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c51 := L.pow.int_defined (e) j1 (by simp_all)
  have c3p : P.pow (f) ((2 * ((j1 : ℤ) : 𝕜))) = ((f) ^ j1) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← L.pow.pow_int]; push_cast; ring_nf
  have c3pd := L.pow.int_defined (f) ((2) * j1) (by simp_all)
  push_cast at c3pd
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w2 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z11 := congrArg (· ^ j1) f1
    simp only [mul_zpow] at z11
    simp only [← hu1] at nu10 nu11 u1n w4 w5 ⊢
    try simp only [w2, w4, w5, c3p, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z11, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, natPow_zpow,
      inv_pow]
    try generalize P.pow u0b (q) = yv0 at *
    try generalize P.pow u1b (m) = yv1 at *
    try generalize P.pow u1b ((2 * q)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule6_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule6.conditions rule6.body rule6.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule6] at hc'
  simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule6] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "f")) (by
      have h := hF.self_of_nhds
      slope_values [rule6] at h
      exact left_ne_zero_of_mul ((Laws.complexWith E).pow.ne_zero _ _
        (show (PowerExt.complexWith E).powDefined ((env "f") * t) ((env "m")) by grind)))).const_add
          (0)).congr fun v => by
      slope_values [rule6]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule6.heads]) rule6_cut (.inl rfl)
    fun E => rule6_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule6]))

theorem rule107_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule107.conditions rule107.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.int 4)))), (.int 0))]) :
    AntiderivRecHoldsF I P "x" rule107.conditions F' rule107.result rule107.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule107] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * x ^ 2) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have ew : d * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ + -1 * e * x ^ 2 * (d ^ 2 + -1 * e ^ 2 * x ^ 4)⁻¹ =
      (d + e * x ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rule107_simpleZeros {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    SimpleZeros I P rule107.conditions rule107.body rule107.excluded := by
  intro env hc t hF e he
  slope_values [rule107] at hc
  simp only [rule107, List.mem_singleton] at he
  obtain rfl := he
  refine ⟨fun v => env "d" ^ 2 + -1 * env "e" ^ 2 * v ^ 4, _, .of_forall fun v => ⟨?_, ?_⟩,
    ((hasDerivAt_pow 4 t).const_mul _).const_add _, fun h0 h1 => ?_⟩
  · slope_values [rule107]
  · slope_values [rule107]
  · have d0 : env "d" ≠ 0 := by grind
    have e0 : env "e" ≠ 0 := by grind
    have t0 : t = 0 := by simpa [e0] using h1
    simp [t0, d0] at h0

theorem rule107_v2fractional_real : CRule.HoldsFX rule107.heads rule107 .real := by
  refine ⟨by simp [Supported, rule107.heads], fun E _ =>
      ⟨(rule107_simpleZeros (Laws.realWith E)).isolated (Laws.realWith E),
    rule107_holdsF (Laws.realWith E) (PowerIdentities.realWith E)
    (bases_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "x") (.int 4))))]
      _ fun env hc x hF hp => ?_)⟩⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule107] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "f" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact q1.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule107] at h
      exact h)
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rule107] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hg : (PowerExt.realWith E).powDefined (f * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  exact defined_of_mul_or hg x0 rfl

theorem rule107_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule107.conditions rule107.body rule107.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule107] at hc'
  simp only [rule107, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule107] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule107]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule107_v2fractional_complex : CRule.HoldsFX rule107.heads rule107 .complex :=
  holdsFX_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule107.heads]) rule107_cut 
    (fun E => rule107_simpleZeros (Laws.complexWith E))
    fun E => rule107_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule107]))

end OSR.Rubi.S1_2_2_4
