module

public import OSR.Rubi.C1.S1_1_2_2.StatedLocallyConstantFactor
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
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
    (hN.mono fun v hv => by slope_values [rule10] at hv; exact hv.1) fun _ => hc.2.2.1)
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
    (hF.mono fun v hv => by slope_values [rule10] at hv; exact hv.1) fun _ => hc.2.2.1)
  have b0 : 0 < env "b" := by
    have h := positive_of_defined hc.1
    slope_values [rule10] at h
    exact h
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have hT : (PowerExt.realWith E).powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hx.2.1.resolve_left fun ⟨k, hk, _⟩ => not_quarter 5 (by decide)
      ⟨k, by exact_mod_cast hk⟩
  have u0 : 0 < a + b * x ^ 2 := hT.resolve_right fun ⟨_, k, hk⟩ =>
    not_quarter 5 (by decide) ⟨k, by exact_mod_cast hk⟩
  have h3 : 0 < 1 + a * (b * x ^ 2)⁻¹ := by
    rw [show 1 + a * (b * x ^ 2)⁻¹ = (a + b * x ^ 2) * (b * x ^ 2)⁻¹ by field_simp; ring]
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
      slope_values [rule22] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule22] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule22.heads]) rule22_cut (.inl rfl)
    fun E => rule22_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule22]))

theorem rule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule19.conditions rule19.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow
        (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.int (-1))))),
        (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    AntiderivRecHoldsF I P "x" rule19.conditions F' rule19.result rule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have dv00 : P.powDefined ((1 + (a * ((b * (x) ^ 2))⁻¹))) ((1 * (4)⁻¹)) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + (a * ((b * (x) ^ 2))⁻¹))) ((1 * (4)⁻¹))
      (P.pow ((1 + (a * ((b * (x) ^ 2))⁻¹))) ((1 * (4)⁻¹))) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have e0 : (c * x) = (c) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have hu00 : P.powDefined ((c * x)) ((3 * (2)⁻¹)) := by
    have nq := not_integer (x := ((3 * (2)⁻¹) : 𝕜)) 3 2 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or 𝕜 _ I P
    grind
  have ru0 : I.rootDefined ((c * x)) 2 := L.root_of_half _ _ 2 hu00 (by norm_num)
  have u0n : (c * x) ≠ 0 := by
    exact L.pow.ne_zero _ _ hu00
  have u00 : PowerValue P ((c * x)) ((2)⁻¹) (I.root ((c * x)) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  obtain ⟨d2, w2⟩ := ((PowerValue.int L u0n (1)).add L u00).congr (b := (3 * (2)⁻¹))
      (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (a + (b * (x) ^ 2)) = (b) * x ^ 2 * ((1 + (a * ((b * (x) ^ 2))⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have hu10 : P.powDefined ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)) := by
    have nq := not_integer (x := ((1 * (4)⁻¹) : 𝕜)) 1 4 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or 𝕜 _ I P
    grind
  have u10 : PowerValue P ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹))
      (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹))) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((b * (2 * x ^ 1 * 1))) * ((a + (b * (x) ^ 2)))⁻¹ = (2) * x⁻¹ +
      ((a * ((-1) * ((b * (x) ^ 2)) ^ (-2 : ℤ) * (b * (2 * x ^ 1 * 1))))) *
      ((1 + (a * ((b * (x) ^ 2))⁻¹)))⁻¹ := slope_monomial u1n v00n x0 (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (4)⁻¹)) * l1
  · have squ0 := L.root_sq _ ru0
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (c * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w2 squ0 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (a + (b * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + (a * ((b * (x) ^ 2))⁻¹)) = v0b at *
    simp only [w2, L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b ((1 * (4)⁻¹)) = yv0 at *
    generalize I.root u0b 2 = yv1 at *
    generalize P.pow u1b ((1 * (4)⁻¹)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1) | (field_simp; simp only [squ0, f0]; ring1)

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real := by
  refine ⟨by simp [Supported, rule19.heads], fun E _ => rule19_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule19] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((1 * (4)⁻¹) : ℝ) = j) ∨ 0 < env "b" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule19] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hx0 : ((c * x)) ≠ 0 := L.pow.ne_zero _ ((3 * (2)⁻¹)) (by
    have nq := not_integer (x := ((3 * (2)⁻¹) : ℝ)) 3 2 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or ℝ _ (Interp.real.withExt E) (PowerExt.realWith E)
    grind)
  have x0 : x ≠ 0 := by
    first
      | assumption
      | grind
  have e0 : (a + (b * (x) ^ 2)) = ((b) * x ^ 2) * ((1 + (a * ((b * (x) ^ 2))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by
    have nq := not_integer (x := ((1 * (4)⁻¹) : ℝ)) 1 4 (by decide) (by norm_num)
    have pd := @Laws.defined_of_or ℝ _ (Interp.real.withExt E) (PowerExt.realWith E)
    grind) (hk0.imp id fun h => mul_pos h (by positivity)) e0

theorem rule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule19.conditions rule19.body rule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule19] at hc'
  simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨(hF.and (eventually_ne_nhds t0)).mono fun v hv => by
      obtain ⟨hv, v0⟩ := hv
      slope_values [rule19] at hv ⊢
      grind,
      (((((Varies.sq t).const_mul (c := (env "b")) (by grind)).inv
        ((eventually_ne_nhds t0).mono fun v hv => by
      have v0 : v ≠ 0 := hv
      first
        | exact mul_ne_zero (by grind) v0
        | exact mul_ne_zero (by grind) (pow_ne_zero _ v0)
        | exact pow_ne_zero _ v0
        | exact v0)).const_mul (c := (env "a")) (by grind)).const_add (1)).congr fun v => by
      slope_values [rule19]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule19.heads]) rule19_cut (.inl rfl)
    fun E => rule19_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule19]))

end OSR.Rubi.S1_1_2_2
