module

public import OSR.Rubi.C1.S1_1_3_2.StatedLocallyConstantFactor
public import OSR.Toolkit.ExcludedPoints
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LocallyConstantBases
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
  generalize env "a" = a, env "b" = b at *
  have h : 0 < b * a⁻¹ := hc.1.2
  have h2 : 0 < a * b⁻¹ := by simpa [mul_comm] using inv_pos.2 h
  have h3 : 0 < 1 + a * (b * x ^ 4)⁻¹ := by
    rw [mul_inv, ← mul_assoc]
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

end OSR.Rubi.S1_1_3_2
