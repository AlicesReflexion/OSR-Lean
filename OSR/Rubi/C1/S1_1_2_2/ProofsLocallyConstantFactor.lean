module

public import OSR.Rubi.C1.S1_1_2_2.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (N : NearLaws I P) {F' : Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow
        (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1))))),
        (.app2 .mul (.int 5) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  have x0 : x ≠ 0 := right_ne_zero_of_mul (N.radicand (fun y => env "c" * y) (env "c") x
    (by simpa using (hasStrictDerivAt_id x).const_mul (env "c"))
    (hN.mono fun v hv => by slope_values [rule10] at hv; exact hv.1) fun _ => hc.2.1)
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨h0, h1, h2⟩ := hF
  have d1 : P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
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
  have e : a + b * x ^ 2 = b * x ^ 2 * (1 + a * (b * x ^ 2)⁻¹) := by field_simp; ring
  have r0 := L.root_sq _ h0
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination 1 * 4⁻¹ * inverse_binomial_slope_two x0 b0 u0
  · rw [e3, e4]
    generalize P.pow (1 + a * (b * x ^ 2)⁻¹) (1 * 4⁻¹) = X1 at *
    generalize P.pow (a + b * x ^ 2) (1 * 4⁻¹) = X2 at *
    generalize 1 + a * (b * x ^ 2)⁻¹ = X3 at *
    rw [e]
    field_simp

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
      (.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  have N := NearLaws.realWith E
  have x0 : x ≠ 0 := right_ne_zero_of_mul (N.radicand (fun y => env "c" * y) (env "c") x
    (by simpa using (hasStrictDerivAt_id x).const_mul (env "c"))
    (hF.mono fun v hv => by slope_values [rule10] at hv; exact hv.1) fun _ => hc.2.1)
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have h : 0 < b * a⁻¹ := hc.1.2
  have h2 : 0 < a * b⁻¹ := by simpa [mul_comm] using inv_pos.2 h
  have h3 : 0 < 1 + a * (b * x ^ 2)⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    positivity
  exact .inl h3

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) ((eventually_ne_nhds t0).mono fun v hv => by
      slope_values [rule10]
      simp_all)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem rule22_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule22.conditions rule22.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule22.conditions F' rule22.result rule22.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule22] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (c : 𝕜) ≠ 0 := by simp_all
  have e0 : (c * x) = (c) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c * x)) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((c * x)) 2 * (I.root (x) 2)⁻¹ * I.root (x) 2 = I.root ((c * x)) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := ratio_slope (u' := (c * 1)) (v' := 1) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real := by
  refine ⟨by simp [Supported, rule22.heads], fun E _ => rule22_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule22] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule22] at h
      exact h)
  have u0 : (env "c" * x) ≠ 0 := by
    obtain ⟨q1, q2⟩ := hc
    refine (NearLaws.realWith E).radicand_linear (a := 0) (b := env "c")
      (f := fun x => (env "c" * x)) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rule22] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : (c * x) = (c) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule22_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule22.conditions rule22.body rule22.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule22] at hc'
  simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule22] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule22] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22.heads]) rule22_cut (.inl rfl)
    fun E => rule22_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule22]))

end OSR.Rubi.S1_1_2_2
