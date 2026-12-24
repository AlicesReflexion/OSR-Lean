module

public import OSR.Rubi.C7.S7_3_4.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 7.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule28_listRule42Section7_3_1_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule28_listRule42Section7_3_1.conditions rule28_listRule42Section7_3_1.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule28_listRule42Section7_3_1.conditions F'
      rule28_listRule42Section7_3_1.result rule28_listRule42Section7_3_1.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule28_listRule42Section7_3_1] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d + (e * (x) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2 * (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2)⁻¹ = (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
        ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * h5
      | (simp only [mul_inv]; linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹))))
        (p)) * h5)

theorem rule28_listRule42Section7_3_1_v2fractional_real : CRule.HoldsFX
    rule28_listRule42Section7_3_1.heads rule28_listRule42Section7_3_1 .real := by
  refine ⟨by simp [Supported, rule28_listRule42Section7_3_1.heads], fun E _ =>
      rule28_listRule42Section7_3_1_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule28_listRule42Section7_3_1] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q2
      slope_values [rule28_listRule42Section7_3_1] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule28_listRule42Section7_3_1_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule28_listRule42Section7_3_1.conditions rule28_listRule42Section7_3_1.body
      rule28_listRule42Section7_3_1.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule28_listRule42Section7_3_1] at hc'
  simp only [rule28_listRule42Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule28_listRule42Section7_3_1] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rule28_listRule42Section7_3_1] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule28_listRule42Section7_3_1] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule28_listRule42Section7_3_1_v2fractional_complex : CRule.HoldsFX
    rule28_listRule42Section7_3_1.heads rule28_listRule42Section7_3_1 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule28_listRule42Section7_3_1.heads])
      rule28_listRule42Section7_3_1_cut (.inl rfl)
    fun E => rule28_listRule42Section7_3_1_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule28_listRule42Section7_3_1]))

theorem rule96_listRule108Section7_3_1_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule96_listRule108Section7_3_1.conditions rule96_listRule108Section7_3_1.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule96_listRule108Section7_3_1.conditions F'
      rule96_listRule108Section7_3_1.result rule96_listRule108Section7_3_1.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule96_listRule108Section7_3_1] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d + (e * (x) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2 * (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ *
      (I.root ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) 2)⁻¹ = (I.root ((d + (e * (x) ^ 2))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * (x)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
        ((a + (b * I.fn .arctanh (((c * x))⁻¹)))) (p)) * (x)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (P.pow ((a + (b * I.fn .arctanh (((c * x))⁻¹))))
        (p)) * (x)⁻¹ * h5)

theorem rule96_listRule108Section7_3_1_v2fractional_real : CRule.HoldsFX
    rule96_listRule108Section7_3_1.heads rule96_listRule108Section7_3_1 .real := by
  refine ⟨by simp [Supported, rule96_listRule108Section7_3_1.heads], fun E _ =>
      rule96_listRule108Section7_3_1_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule96_listRule108Section7_3_1] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := positive_of_defined q2
      slope_values [rule96_listRule108Section7_3_1] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule96_listRule108Section7_3_1_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule96_listRule108Section7_3_1.conditions rule96_listRule108Section7_3_1.body
      rule96_listRule108Section7_3_1.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule96_listRule108Section7_3_1] at hc'
  simp only [rule96_listRule108Section7_3_1, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule96_listRule108Section7_3_1] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rule96_listRule108Section7_3_1] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule96_listRule108Section7_3_1] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule96_listRule108Section7_3_1_v2fractional_complex : CRule.HoldsFX
    rule96_listRule108Section7_3_1.heads rule96_listRule108Section7_3_1 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule96_listRule108Section7_3_1.heads])
      rule96_listRule108Section7_3_1_cut (.inl rfl)
    fun E => rule96_listRule108Section7_3_1_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule96_listRule108Section7_3_1]))

theorem rule42_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule42.conditions rule42.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "q"))]) :
    AntiderivRecHoldsF I P "x" rule42.conditions F' rule42.result rule42.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule42] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : (d) = (d) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.half_under (m := q) hj (by ring) (by grind) (hz0) k0 e0
  have l := ratio_slope (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow ((a + (b * I.fn .arctanh ((c * x))))) (p)) * h5

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real := by
  refine ⟨by simp [Supported, rule42.heads], fun E _ => rule42_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule42] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "q" : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [rule42] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule42_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule42.conditions rule42.body rule42.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule42] at hc'
  simp only [rule42, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule42] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rule42] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule42] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule42.heads]) rule42_cut (.inl rfl)
    fun E => rule42_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule42]))

theorem rule108_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule108.conditions rule108.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))), (.var "q"))]) :
    AntiderivRecHoldsF I P "x" rule108.conditions F' rule108.result rule108.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule108] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : (d) = (d) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((q + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.half_under (m := q) hj (by ring) (by grind) (hz0) k0 e0
  have l := ratio_slope (u' := (e * (2 * x ^ 1 * 1))) (v' := (((-1) * (c) ^ 2) * (2 * x ^ 1 * 1)))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow (x) (m)) * (P.pow ((a + (b * I.fn .arctanh ((c * x))))) (p)) * h5

theorem rule108_v2fractional_real : CRule.HoldsFX rule108.heads rule108 .real := by
  refine ⟨by simp [Supported, rule108.heads], fun E _ => rule108_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule108] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "q" : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [rule108] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (d + (e * (x) ^ 2)) = (d) * ((1 + (((-1) * (c) ^ 2) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule108_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule108.conditions rule108.body rule108.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule108] at hc'
  simp only [rule108, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule108] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := ((-1) * ((env "c")) ^ 2)) (by
      slope_values [rule108] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rule108] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule108_v2fractional_complex : CRule.HoldsFX rule108.heads rule108 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule108.heads]) rule108_cut (.inl rfl)
    fun E => rule108_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule108]))

end OSR.Rubi.S7_3_4
