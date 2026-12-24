module

public import OSR.Rubi.C1.S1_1_2_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.2.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule10_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule10.conditions rule10.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule10.conditions F' rule10.result rule10.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule10] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : P.powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) (u' := (b * (2 * x ^ 1 * 1))) (v' := (d * (2 * x ^ 1 * 1)))
    (z' := ((b * d) * (4 * x ^ 3 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule10_v2fractional_real : CRule.HoldsFX rule10.heads rule10 .real := by
  refine ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule10] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExt.realWith E).powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule10_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule10.conditions rule10.body rule10.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule10] at hc'
  simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [rule10])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule10.heads]) rule10_cut (.inl rfl)
    fun E => rule10_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule10]))

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule4.conditions rule4.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))), (.var "p"))])
        :
    AntiderivRecHoldsF I P "x" rule4.conditions F' rule4.result rule4.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule4] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have k0 : (b * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : b ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (a + (b * P.pow (x) (n))) = (b * (d)⁻¹) * ((c + (d * P.pow (x) (n)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * P.pow (x) (n))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * P.pow (x) (n))) p := by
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
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((a + (b * P.pow (x) (n)))) (p) * (P.pow ((c + (d * P.pow (x) (n)))) (p))⁻¹ *
      P.pow ((c + (d * P.pow (x) (n)))) (p) = P.pow ((a + (b * P.pow (x) (n)))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := ratio_slope (u' := (b * (n * P.pow x (n + -1)))) (v' := (d * (n * P.pow x (n + -1)))) u0
      v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((c + (d * P.pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · rw [g0']; linear_combination (u) * (P.pow ((c + (d * P.pow (x) (n)))) (q)) * h5

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real := by
  refine ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule4] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "b" * (env "d")⁻¹ := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact q2.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule4] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "q" =
      q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (b * (PowerExt.realWith E).pow (x) (n))) = (b * (d)⁻¹) *
      ((c + (d * (PowerExt.realWith E).pow (x) (n)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have hx : (PowerExt.realWith E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.dom_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExt.realWith E).pow x (2 * n + -1) = (PowerExt.realWith E).pow x n *
      (PowerExt.realWith E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  exact defined_of_mul_or (by grind) hk e0

theorem rule4_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule4.conditions rule4.body rule4.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule4] at hc'
  simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule4] at hv ⊢
      try grind,
      (((varies_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rule4] at hv
      grind)).const_mul (c := (env "d")) (by
      slope_values [rule4] at hc
      grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rule4] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule4.heads]) rule4_cut (.inl rfl)
    fun E => rule4_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule4]))

theorem rule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule54.conditions rule54.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule54.conditions F' rule54.result rule54.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule54] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (a)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (x) ^ 2))) 2 := by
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
  have h5 : I.root ((a + (b * (x) ^ 2))) 2 * (I.root ((1 + ((b * (a)⁻¹) * (x) ^ 2))) 2)⁻¹ * I.root
      ((1 + ((b * (a)⁻¹) * (x) ^ 2))) 2 = I.root ((a + (b * (x) ^ 2))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := ratio_slope (u' := (b * (2 * x ^ 1 * 1))) (v' := ((b * (a)⁻¹) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination (I.root ((c + (d * (x) ^ 2))) 2)⁻¹ * h5

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real := by
  refine ⟨by simp [Supported, rule54.heads], fun E _ => rule54_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule54] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule54] at h
      exact h)
  have u0 : (env "a" + (env "b" * (x) ^ 2)) ≠ 0 := by
    obtain ⟨q1, q2, q3⟩ := hc
    refine (NearLaws.realWith E).radicand_pow (a := env "a") (b := env "b") 1
      (f := fun x => (env "a" + (env "b" * (x) ^ 2))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind) (by grind)
    slope_values [rule54] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * (x) ^ 2)) = (a) * ((1 + ((b * (a)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule54_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule54.conditions rule54.body rule54.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule54] at hc'
  simp only [rule54, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule54] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "b") * ((env "a"))⁻¹)) (by
      slope_values [rule54] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule54] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54.heads]) rule54_cut (.inl rfl)
    fun E => rule54_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule54]))

theorem rule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule47.conditions rule47.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1))))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule47.conditions F' rule47.result rule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule47] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (c : 𝕜) ≠ 0 := by simp_all
  have e0 : (c + (d * (x) ^ 2)) = (c) * ((1 + ((d * (c)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * (x) ^ 2))) 2 := by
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
  have h5 : I.root ((1 + ((d * (c)⁻¹) * (x) ^ 2))) 2 * (I.root ((c + (d * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + ((d * (c)⁻¹) * (x) ^ 2))) 2)⁻¹ = (I.root ((c + (d * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * (2 * x ^ 1 * 1))) (v' := ((d * (c)⁻¹) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * (x) ^ 2))) 2)⁻¹ * h5)

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real := by
  refine ⟨by simp [Supported, rule47.heads], fun E _ => rule47_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule47] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule47] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * (x) ^ 2)) = (c) * ((1 + ((d * (c)⁻¹) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * (x) ^ 2)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule47.conditions rule47.body rule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule47] at hc'
  simp only [rule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule47] at hv ⊢
      grind,
      (((Varies.sq t).const_mul (c := ((env "d") * ((env "c"))⁻¹)) (by
      slope_values [rule47] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule47] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule47.heads]) rule47_cut (.inl rfl)
    fun E => rule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule47]))

theorem rule1_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule1.conditions rule1.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p"))),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q")))]) :
    AntiderivRecHoldsF I P "x" rule1.conditions F' rule1.result rule1.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule1] at hc hF hz ⊢
  generalize env "b" = b, env "d" = d, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  generalize I.ext.fn "k1" [q] = K2 at *
  obtain ⟨⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩⟩ := hc
  subst hj1
  subst hj2
  have a0 : PowerValue P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have a2 : PowerValue P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (((a1.add L a2).add L ((a0.zpow L j1).zpow L (-1))).add L
      ((a0.zpow L j2).zpow L (-1))).congr (b := (n * ((p + ((-1) * ((j1 : ℤ) : 𝕜))) +
      (q + ((-1) * ((j2 : ℤ) : 𝕜)))))) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L a2).congr (b := (n * (p + q))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := ((PowerValue.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    try simp only [w2, w3, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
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
  have e1 : (d * P.pow (x) (n)) = (d) * P.pow x (n) := by
    try simp only [w2, w3, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P ((d * P.pow (x) (n))) (q) (P.pow ((d * P.pow (x) (n))) (q)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d7 := u10.1
  obtain ⟨d8, w8⟩ := (u10.add L ((PowerValue.int L u1n j2).zpow L (-1))).congr
      (b := (q + ((-1) * ((j2 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c81 := L.pow.int_defined (b) j1 (by simp_all)
  have c82 := L.pow.int_defined (d) j2 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (d * P.pow (x) (n)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w8 ⊢
    try simp only [w2, w3, w4, w6, w8, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w2, w3, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      natPow_zpow, inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((n * p)) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    try generalize P.pow u1b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule1_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule1.conditions rule1.body rule1.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule1] at hc'
  simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule1] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule1]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule1.heads]) rule1_cut (.inl rfl)
    fun E => rule1_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule1]))

theorem rule9_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule9.conditions rule9.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))
        (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule9.conditions F' rule9.result rule9.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule9] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨k0, j, hj⟩, q2, q3, q4, q5, q6, q7⟩ := hc
  subst hj
  obtain ⟨hR, hS⟩ := hF
  obtain ⟨hW, hT⟩ := hz
  have hT2 : P.pow (-1 * a * c + -1 * b * d * x ^ 4) p =
      P.pow (a + b * x ^ 2) p * P.pow (-1 * c + -1 * d * x ^ 2) p := by
    have e1 : -1 * a * c + -1 * b * d * x ^ 4 =
        (a + b * x ^ 2) * (-1 * c + -1 * d * x ^ 2) := by
      linear_combination x ^ 2 * q2
    have hi : (∃ n : ℤ, p = n) → P.pow (-1 * a * c + -1 * b * d * x ^ 4) p =
        P.pow (a + b * x ^ 2) p * P.pow (-1 * c + -1 * d * x ^ 2) p := by
      rintro ⟨n, rfl⟩
      rw [e1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]
    rcases q3 with h | ha
    · exact hi h
    rcases q4 with h | ⟨-, hk⟩
    · exact hi h
    have e2 : a + -(b * x ^ 2) = (-1 * c * a⁻¹)⁻¹ * (-1 * c + -1 * d * x ^ 2) := by
      have c0 : c ≠ 0 := by
        rintro rfl
        exact mul_ne_zero q5 q7 (by linear_combination q2)
      field_simp
      linear_combination -x ^ 2 * q2
    have e3 : -1 * c + -1 * d * x ^ 2 = -1 * c * a⁻¹ * (a + -(b * x ^ 2)) := by
      field_simp
      linear_combination -x ^ 2 * q2
    have hE : P.powDefined (a + -(b * x ^ 2)) p := e2 ▸ J.mul_pos _ _ _ (J.pos_inv _ hk) hW
    obtain ⟨-, m1⟩ := L.take_constant (.inr hk) e3 hW hE
    obtain ⟨-, m2⟩ := L.take_conjugates J (z := b * x ^ 2) (.inr ha) rfl (sub_eq_add_neg _ _).symm
      (.inr hk) (e1.trans (by rw [e3]; ring)) hT hR hE
    rw [m2, m1]
    ring
  have s0 := L.pow.ne_zero _ _ hS
  have w0 := L.pow.ne_zero _ _ hW
  have ew : -1 * c + -1 * d * x ^ 2 = -(c + d * x ^ 2) := by ring
  obtain ⟨m3, m4⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hS hS (by push_cast; ring)
  obtain ⟨m5, m6⟩ := L.alg.combo L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  have m7 := L.pow.int_defined (-1) j (by norm_num)
  refine ⟨hT, by grind, ?_, ?_⟩
  · rw [ew]
    field_simp
    ring
  · have n1 := L.pow_ne hW
    have n2 : (-1 : 𝕜) ^ j ≠ 0 := zpow_ne_zero _ (by norm_num)
    have n3 := zpow_ne_zero j s0
    rw [hT2, m4, m6, L.pow.pow_int]
    have e4 : (-1 * c + -1 * d * x ^ 2) ^ (-j) = ((-1) ^ j * (c + d * x ^ 2) ^ j)⁻¹ := by
      rw [ew, neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_neg, mul_inv]
    simp only [e4, zpow_neg, zpow_zero, zpow_one, mul_one]
    clear e4 hT2 m6
    generalize P.pow (-1 * c + -1 * d * x ^ 2) p = w at *
    field_simp

theorem rule9_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule9.conditions rule9.body rule9.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule9] at hc'
  simp only [rule9, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * (env "d"))) (by grind)).const_add
        (((-1) * (env "c")))).congr fun v => by
      slope_values [rule9]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule9] at hv ⊢
      try grind,
      (((varies_fourth t).const_mul (c := (((-1) * (env "b")) * (env "d"))) (by grind)).const_add
        ((((-1) * (env "a")) * (env "c")))).congr fun v => by
      slope_values [rule9]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule9.heads]) rule9_cut (.inl rfl)
    fun E => rule9_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule9]))

theorem rule53_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P rule53.conditions rule53.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule53.conditions F' rule53.result rule53.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule53] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain ⟨h1, h2⟩ := hz
  have ew : 1 + -1 * b * x ^ 2 * a⁻¹ = 1 - b * x ^ 2 * a⁻¹ := by ring
  have ep : 1 + -1 * b ^ 2 * x ^ 4 * (a ^ 2)⁻¹ =
      (1 + b * x ^ 2 * a⁻¹) * (1 - b * x ^ 2 * a⁻¹) := by
    field_simp
    ring
  have et : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by
    field_simp
  have es : c + d * x ^ 2 = c * (1 - b * x ^ 2 * a⁻¹) := by
    field_simp
    linear_combination x ^ 2 * q1
  rw [ew] at h2 ⊢
  rw [ep]
  obtain ⟨h3, m2⟩ := J.conj 1 (b * x ^ 2 * a⁻¹) 2⁻¹ J.one h1 h2
  have p0 := L.pow.ne_zero _ _ h1
  have p1 := L.pow.ne_zero _ _ h2
  have r1 := L.root_of_half _ _ 1 h1 (by norm_num)
  have r2 := L.root_of_half _ _ 1 h2 (by norm_num)
  have r3 := L.root_of_half _ _ 1 h3 (by norm_num)
  rw [L.pow_half _ p0, L.pow_half _ p1, L.pow_half _ (mul_ne_zero p0 p1)] at m2
  have t0 : a + b * x ^ 2 ≠ 0 := et ▸ mul_ne_zero (by grind) p0
  have s0 : c + d * x ^ 2 ≠ 0 := es ▸ mul_ne_zero (by grind) p1
  have r4 : I.rootDefined (a + b * x ^ 2) 2 := by grind
  have r5 : I.rootDefined (c + d * x ^ 2) 2 := by grind
  have n1 := L.root_ne r1 p0
  have n2 := L.root_ne r2 p1
  have n4 := L.root_ne r4 t0
  have n5 := L.root_ne r5 s0
  have q0 := mul_ne_zero p0 p1
  refine ⟨by grind, ⟨⟨q4, ⟨pow_ne_zero 2 q4, q0⟩, r3⟩, ⟨t0, r4⟩, s0, r5⟩, ?_, ?_⟩
  · have d0 : d = -(b * c) * a⁻¹ := by
      field_simp
      linear_combination q1
    have g : a - b * x ^ 2 ≠ 0 := by
      intro h
      refine p1 ?_
      field_simp
      linear_combination h
    rw [es, d0]
    have p2 : 1 - b * x ^ 2 * a⁻¹ = (a - b * x ^ 2) * a⁻¹ := by field_simp
    have p3 : 1 + b * x ^ 2 * a⁻¹ = (a + b * x ^ 2) * a⁻¹ := by field_simp
    rw [p2, p3]
    field_simp
    ring
  · have s1 := L.root_sq _ r1
    have s4 := L.root_sq _ r4
    rw [m2]
    nth_rw 2 [et] at s4
    generalize I.root (1 + b * x ^ 2 * a⁻¹) 2 = y1 at *
    generalize I.root (1 - b * x ^ 2 * a⁻¹) 2 = y2 at *
    generalize I.root (a + b * x ^ 2) 2 = y3 at *
    generalize I.root (c + d * x ^ 2) 2 = y4 at *
    rw [← s1] at s4
    clear s1 m2
    field_simp
    linear_combination -s4

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real := by
  refine ⟨by simp [Supported, rule53.heads], fun E _ => rule53_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule53] at hc hx ⊢
  have x0 : 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    have h := positive_of_defined q2
    slope_values [rule53] at h
    exact h
  have x1 : 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    have h := positive_of_defined q3
    slope_values [rule53] at h
    exact h
  have t1 : env "a" + env "b" * x ^ 2 ≠ 0 := by
    intro h
    have m : IsLocalMin (fun v => env "a" + env "b" * v ^ 2) x := hF.mono fun v hv => by
      slope_values [rule53] at hv
      have k := L.root_sq _ hv.1
      change env "a" + env "b" * x ^ 2 ≤ env "a" + env "b" * v ^ 2
      rw [h, ← k]
      exact sq_nonneg _
    have k := m.hasDerivAt_eq_zero (((hasDerivAt_pow 2 x).const_mul _).const_add _)
    have b0 : env "b" ≠ 0 := by grind
    have hx0 : x = 0 := by simpa [b0] using k
    rw [hx0] at h
    simp at h
    exact x0.ne' h
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have r1 : (Interp.real.withExt E).rootDefined (a + b * x ^ 2) 2 := by grind
  have r2 : (Interp.real.withExt E).rootDefined (c + d * x ^ 2) 2 := by grind
  have t2 : 0 ≤ a + b * x ^ 2 := L.root_sq _ r1 ▸ sq_nonneg _
  have s2 : 0 ≤ c + d * x ^ 2 := L.root_sq _ r2 ▸ sq_nonneg _
  have s1 : c + d * x ^ 2 ≠ 0 := by
    intro h
    have k := (L.root_sq _ r2).trans h
    exact (show _ ≠ (0 : ℝ) from hx.2.2) (pow_eq_zero_iff two_ne_zero |>.1 k)
  have e1 : a + b * x ^ 2 = a * (1 + b * x ^ 2 * a⁻¹) := by
    field_simp
  have e2 : c + d * x ^ 2 = c * (1 + -1 * b * x ^ 2 * a⁻¹) := by
    field_simp
    linear_combination x ^ 2 * q1
  exact ⟨.inl ((mul_pos_iff_of_pos_left x0).1 (e1 ▸ lt_of_le_of_ne t2 t1.symm)),
    .inl ((mul_pos_iff_of_pos_left x1).1 (e2 ▸ lt_of_le_of_ne s2 s1.symm))⟩

theorem rule53_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule53.conditions rule53.body rule53.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule53] at hc'
  simp only [rule53, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule53] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "b") * ((env "a"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule53]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule53] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * (env "b")) * ((env "a"))⁻¹) (by grind)).const_add
        (1)).congr fun v => by
      slope_values [rule53]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule53.heads]) rule53_cut (.inl rfl)
    fun E => rule53_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule53]))

end OSR.Rubi.S1_1_2_3
