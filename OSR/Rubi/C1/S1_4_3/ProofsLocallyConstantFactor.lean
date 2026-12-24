module

public import OSR.Rubi.C1.S1_4_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.4.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_4_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule23_miscellaneous_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule23_miscellaneous.conditions rule23_miscellaneous.body F'
      [((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule23_miscellaneous.conditions F' rule23_miscellaneous.result
      rule23_miscellaneous.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule23_miscellaneous] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((g + (h * x)) + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.half_over (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := ratio_slope (u' := ((h * 1) + (i * (2 * x ^ 1 * 1))))
      (v' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · first
      | linear_combination (P.pow (((d + (e * x)) + (f * I.root (((a + (b * x)) + (c * (x) ^ 2)))
        2))) (n)) * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
        (((d + (e * x)) + (f * I.root (((a + (b * x)) + (c * (x) ^ 2))) 2))) (n)) * h5
      | (simp only [mul_inv]; linear_combination (P.pow (((d + (e * x)) +
        (f * I.root (((a + (b * x)) + (c * (x) ^ 2))) 2))) (n)) * h5)

theorem rule23_miscellaneous_v2fractional_real : CRule.HoldsFX rule23_miscellaneous.heads
    rule23_miscellaneous .real := by
  refine ⟨by simp [Supported, rule23_miscellaneous.heads], fun E _ => rule23_miscellaneous_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule23_miscellaneous] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q5
      slope_values [rule23_miscellaneous] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule23_miscellaneous_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule23_miscellaneous.conditions rule23_miscellaneous.body rule23_miscellaneous.offCutComplex :=
      by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule23_miscellaneous] at hc'
  simp only [rule23_miscellaneous, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule23_miscellaneous] at hv ⊢
      try grind,
      (varies_trinomial ((env "a")) (b := (env "b")) (c := (env "c")) (by
      slope_values [rule23_miscellaneous] at hc
      grind) t).congr fun v => by
      slope_values [rule23_miscellaneous] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule23_miscellaneous_v2fractional_complex : CRule.HoldsFX rule23_miscellaneous.heads
    rule23_miscellaneous .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule23_miscellaneous.heads])
      rule23_miscellaneous_cut (.inl rfl)
    fun E => rule23_miscellaneous_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule23_miscellaneous]))

theorem rule24_miscellaneous_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule24_miscellaneous.conditions rule24_miscellaneous.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule24_miscellaneous.conditions F' rule24_miscellaneous.result
      rule24_miscellaneous.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule24_miscellaneous] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (g + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (((-1) * 1) * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.half_over (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := ratio_slope (u' := (i * (2 * x ^ 1 * 1))) (v' := (c * (2 * x ^ 1 * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · first
      | linear_combination (P.pow (((d + (e * x)) + (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5
      | linear_combination (norm := (ring_nf; done)) (P.pow
        (((d + (e * x)) + (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5
      | (simp only [mul_inv]; linear_combination (P.pow (((d + (e * x)) +
        (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5)

theorem rule24_miscellaneous_v2fractional_real : CRule.HoldsFX rule24_miscellaneous.heads
    rule24_miscellaneous .real := by
  refine ⟨by simp [Supported, rule24_miscellaneous.heads], fun E _ => rule24_miscellaneous_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule24_miscellaneous] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q4
      slope_values [rule24_miscellaneous] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule24_miscellaneous_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule24_miscellaneous.conditions rule24_miscellaneous.body rule24_miscellaneous.offCutComplex :=
      by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule24_miscellaneous] at hc'
  simp only [rule24_miscellaneous, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule24_miscellaneous] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c")) (by
      slope_values [rule24_miscellaneous] at hc
      grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule24_miscellaneous] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule24_miscellaneous_v2fractional_complex : CRule.HoldsFX rule24_miscellaneous.heads
    rule24_miscellaneous .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule24_miscellaneous.heads])
      rule24_miscellaneous_cut (.inl rfl)
    fun E => rule24_miscellaneous_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule24_miscellaneous]))

theorem rule25_miscellaneous_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule25_miscellaneous.conditions rule25_miscellaneous.body F'
      [((.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
        (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule25_miscellaneous.conditions F' rule25_miscellaneous.result
      rule25_miscellaneous.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule25_miscellaneous] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((g + (h * x)) + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.half_under (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := ratio_slope (u' := ((h * 1) + (i * (2 * x ^ 1 * 1))))
      (v' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow (((d + (e * x)) + (f * I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)))
      (n)) * h5

theorem rule25_miscellaneous_v2fractional_real : CRule.HoldsFX rule25_miscellaneous.heads
    rule25_miscellaneous .real := by
  refine ⟨by simp [Supported, rule25_miscellaneous.heads], fun E _ => rule25_miscellaneous_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule25_miscellaneous] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q5
      slope_values [rule25_miscellaneous] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "h" = h, env "i" = i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : ((g + (h * x)) + (i * (x) ^ 2)) = (i * (c)⁻¹) * (((a + (b * x)) + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule25_miscellaneous_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule25_miscellaneous.conditions rule25_miscellaneous.body rule25_miscellaneous.offCutComplex :=
      by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule25_miscellaneous] at hc'
  simp only [rule25_miscellaneous, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule25_miscellaneous] at hv ⊢
      try grind,
      (varies_trinomial ((env "a")) (b := (env "b")) (c := (env "c")) (by
      slope_values [rule25_miscellaneous] at hc
      grind) t).congr fun v => by
      slope_values [rule25_miscellaneous] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule25_miscellaneous_v2fractional_complex : CRule.HoldsFX rule25_miscellaneous.heads
    rule25_miscellaneous .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule25_miscellaneous.heads])
      rule25_miscellaneous_cut (.inl rfl)
    fun E => rule25_miscellaneous_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule25_miscellaneous]))

theorem rule26_miscellaneous_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {F' : Expr}
    (hB : Bases I P rule26_miscellaneous.conditions rule26_miscellaneous.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule26_miscellaneous.conditions F' rule26_miscellaneous.result
      rule26_miscellaneous.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule26_miscellaneous] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (i * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : i ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (g + (i * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have k1 : ((i * (c)⁻¹)) = (i * (c)⁻¹) := by first | rfl | grind | field_simp
  rw [← k1] at k0 e0
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j := by
    have : (∃ j : ℤ, ((m + (1 * (2)⁻¹))) = j) := by first | assumption | simp_all
    exact this
  obtain ⟨ru, rv, ru0, rv0, d1, h5⟩ := L.half_under (m := m) hj (by ring) (by grind) (hz0) k0 e0
  have l := ratio_slope (u' := (i * (2 * x ^ 1 * 1))) (v' := (c * (2 * x ^ 1 * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · linear_combination (P.pow (((d + (e * x)) + (f * I.root ((a + (c * (x) ^ 2))) 2))) (n)) * h5

theorem rule26_miscellaneous_v2fractional_real : CRule.HoldsFX rule26_miscellaneous.heads
    rule26_miscellaneous .real := by
  refine ⟨by simp [Supported, rule26_miscellaneous.heads], fun E _ => rule26_miscellaneous_holdsF
      (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule26_miscellaneous] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "i" * (env "c")⁻¹ := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact .inr (by
      have h := positive_of_defined q4
      slope_values [rule26_miscellaneous] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "i" =
      i, env "m" = m, env "n" = n at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have e0 : (g + (i * (x) ^ 2)) = (i * (c)⁻¹) * ((a + (c * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule26_miscellaneous_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E)
    (PowerExt.complexWith E) "x"
    rule26_miscellaneous.conditions rule26_miscellaneous.body rule26_miscellaneous.offCutComplex :=
      by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule26_miscellaneous] at hc'
  simp only [rule26_miscellaneous, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule26_miscellaneous] at hv ⊢
      try grind,
      (((Varies.sq t).const_mul (c := (env "c")) (by
      slope_values [rule26_miscellaneous] at hc
      grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rule26_miscellaneous] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule26_miscellaneous_v2fractional_complex : CRule.HoldsFX rule26_miscellaneous.heads
    rule26_miscellaneous .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule26_miscellaneous.heads])
      rule26_miscellaneous_cut (.inl rfl)
    fun E => rule26_miscellaneous_holdsF (Laws.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [rule26_miscellaneous]))

end OSR.Rubi.S1_4_3
