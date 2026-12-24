module

public import OSR.Rubi.C1.S1_2_1_2.StatedConjugateFactors
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.2: a constant taken out of two powers, corrected

With `b = c d / e + a e / d`, the trinomial is `d (1 + e x / d) (a / d + c x / e)`.
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule50_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F' : Expr} {cs : List Cond} (hcs : ∀ env, Conds I P env cs → Conds I P env listRule50_corrected.conditions)
    (hB : Bases I P cs listRule50_corrected.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "m")),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
          (.var "p"))]) :
    AntiderivRecHoldsF I P "x" cs F' listRule50_corrected.result listRule50_corrected.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hcs env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule50_corrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨q1, q2, ⟨_, j, rfl⟩, d0, e0, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨y1, y2, z1⟩ := hz
  obtain ⟨g1, g2⟩ := L.take_constant (p := m) q2
    (show d + e * x = d * (1 + e * x * d⁻¹) by field_simp) h1 y1
  have eQ : a + b * x + c * x ^ 2 = d * (1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have Q0 := L.pow.ne_zero _ _ h2
  have Y0 := L.pow.ne_zero _ _ y2
  have Z0 := L.pow.ne_zero _ _ z1
  have cc : ∀ {u : 𝕜}, P.powDefined u p → P.powDefined u (p + -1 * (j : 𝕜)) ∧
      P.pow u p = P.pow u (p + -1 * (j : 𝕜)) * u ^ j := fun {u} h => by
    have u0 := L.pow.ne_zero _ _ h
    obtain ⟨g, w⟩ := L.alg.combo L.pow (u := u) (p := p) (q := p) 1 0 (-j)
      (p + -1 * (j : 𝕜)) h h (by push_cast; ring)
    refine ⟨g, ?_⟩
    rw [w, zpow_one, zpow_zero, mul_one, zpow_neg, inv_mul_cancel_right₀ (zpow_ne_zero j u0)]
  obtain ⟨k1, w1⟩ := cc h2
  obtain ⟨k2, w2⟩ := cc y2
  obtain ⟨k3, w3⟩ := cc z1
  obtain ⟨k4, w4⟩ := L.alg.combo L.pow (u := d) (p := m) (q := m) 1 0 j (m + (j : 𝕜)) g1 g1
    (by push_cast; ring)
  obtain ⟨k5, w5⟩ := L.alg.add (1 + e * x * d⁻¹) m p y1 y2
  have oh : a * d⁻¹ + c * e⁻¹ * x = a * d⁻¹ + c * x * e⁻¹ := by ring
  rw [oh]
  have n1 := L.alg.ne_zero _ _ k1
  have n2 := L.alg.ne_zero _ _ k2
  have n3 := L.alg.ne_zero _ _ k3
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · have l := product_slope (p + -1 * (j : 𝕜)) Y0 Z0 (z := (a + b * x + c * x ^ 2) * d⁻¹)
      (u' := e * d⁻¹) (v' := c * e⁻¹) (z' := (b + c * (2 * x)) * d⁻¹) (by rw [eQ]; field_simp) (by
        field_simp
        linear_combination -q1)
    have t : (b + c * (2 * x)) * d⁻¹ * ((a + b * x + c * x ^ 2) * d⁻¹)⁻¹ =
        (b + c * (2 * x)) * (a + b * x + c * x ^ 2)⁻¹ := by field_simp
    rw [t] at l
    linear_combination -l
  · rw [g2, w1, w5, w2, w3, w4, zpow_one, zpow_zero, mul_one, eQ, mul_zpow, mul_zpow, ← eQ]
    generalize P.pow (a + b * x + c * x ^ 2) (p + -1 * (j : 𝕜)) = X1 at *
    generalize P.pow (1 + e * x * d⁻¹) (p + -1 * (j : 𝕜)) = X2 at *
    generalize P.pow (a * d⁻¹ + c * x * e⁻¹) (p + -1 * (j : 𝕜)) = X3 at *
    field_simp

theorem listRule50_corrected_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule50_corrected.conditions listRule50_corrected.body listRule50_corrected.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule50_corrected] at hc'
  obtain ⟨-, -, -, d0, e0, c0⟩ := hc'
  simp only [listRule50_corrected, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule50_corrected] at hv ⊢
      exact d0,
      (((Varies.var t).const_mul (c := env "e" * (env "d")⁻¹) (by grind)).const_add 1).congr
        fun v => by
      slope_values [listRule50_corrected]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule50_corrected] at hv ⊢
      exact ⟨d0, e0⟩,
      (((Varies.var t).const_mul (c := env "c" * (env "e")⁻¹) (by grind)).const_add
        (env "a" * (env "d")⁻¹)).congr fun v => by
      slope_values [listRule50_corrected]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule50_corrected_v2fractional_complex : CRule.HoldsFX listRule50_corrected.heads listRule50_corrected .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule50_corrected.heads]) listRule50_corrected_cut (.inl rfl)
    fun E => listRule50_corrected_holdsF (Laws.complexWith E) (fun _ h => h)
      (bases_complex E _ _ _ _ _ (by simp [listRule50_corrected]))

theorem rule42_corrected_v2fractional_complex :
    CRule.HoldsFX rule42_corrected.heads rule42_corrected .complex :=
  listRule50_corrected_v2fractional_complex

theorem listRule50_nondegenerate_corrected_v2fractional_real :
    CRule.HoldsFX listRule50_nondegenerate_corrected.heads listRule50_nondegenerate_corrected
      .real := by
  refine ⟨by simp [Supported, listRule50_nondegenerate_corrected.heads], fun E _ =>
    listRule50_corrected_holdsF (Laws.realWith E) (fun env h => ?_) (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  · slope_values [listRule50_nondegenerate_corrected] at h
    slope_values [listRule50_corrected]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule50_nondegenerate_corrected] at hc
  slope_values [listRule50_corrected] at hx
  slope_values [listRule50_corrected]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  obtain ⟨q1, q2, -, d0, e0, -, q3⟩ := hc
  obtain ⟨h1, h2⟩ := hx
  have eY : d + e * x = d * (1 + e * x * d⁻¹) := by field_simp
  have eQ : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have y1 := defined_of_mul_or (E := E) (p := m) h1 q2 eY
  have Q0 : a + b * x + c * x ^ 2 ≠ 0 := (Laws.realWith E).pow.ne_zero _ _ h2
  have U0 := left_ne_zero_of_mul (eQ ▸ Q0)
  have Z0 := right_ne_zero_of_mul (eQ ▸ Q0)
  have Y0 := right_ne_zero_of_mul (eY ▸ U0)
  by_cases hp : ∃ i : ℤ, p = i
  · exact ⟨y1, .inr ⟨Y0, hp⟩, .inr ⟨Z0, hp⟩⟩
  have hm := q3.resolve_left hp
  have d1 := q2.resolve_left hm
  have u1 : 0 < d + e * x := h1.resolve_right fun h => hm h.2
  have y2 : 0 < 1 + e * x * d⁻¹ := y1.resolve_right fun h => hm h.2
  have Q1 : 0 < a + b * x + c * x ^ 2 := h2.resolve_right fun h => hp h.2
  exact ⟨y1, .inl y2, .inl (pos_of_mul_pos_right (eQ ▸ Q1) u1.le)⟩

theorem rule42_nondegenerate_corrected_v2fractional_real :
    CRule.HoldsFX rule42_nondegenerate_corrected.heads rule42_nondegenerate_corrected .real :=
  listRule50_nondegenerate_corrected_v2fractional_real

end OSR.Rubi.S1_2_1_2
