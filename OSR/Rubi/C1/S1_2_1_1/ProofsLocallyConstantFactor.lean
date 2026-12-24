module

public import OSR.Rubi.C1.S1_2_1_1.Stated
public import OSR.Rubi.C1.S1_2_1_1.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.1: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule2_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule2.conditions listRule2.body listRule2.result
      listRule2.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule2] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have e : c * (a + b * x + c * x ^ 2) = (b * 2⁻¹ + c * x) ^ 2 := by grind
  have u0 := L.of_root_ne hF.1 hF.2
  have w0 : b * 2⁻¹ + c * x ≠ 0 := by grind
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  listRule2_holdsF (Laws.real)

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  listRule2_holdsF (Laws.complex)

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule3.conditions F' rule3.result rule3.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule3] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have hz0 := hz
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (c) * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.square_over (K := K) hj h1 hz0 (by grind) e0
  have l := square_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := (c * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination 1 * h5

theorem rule3_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule3.conditions rule3.body rule3.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule3] at hc'
  simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule3] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rule3]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule3.heads]) rule3_cut (.inl rfl)
    fun E => rule3_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule3]))

theorem rule21_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule21.conditions rule21.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))
        (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul
        (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.pow (.pow (.var "b") (.int 2)) (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule21.conditions F' rule21.result rule21.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule21] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((-1) * b ^ 2) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((-1) * b ^ 2) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((b * x) + (c * (x) ^ 2))) * ((b) ^ 2)⁻¹) =
      (((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((b * x) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((b * x) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((b * x) + (c * (x) ^ 2))) (p) * (P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p))⁻¹ * P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p) = P.pow
      (((b * x) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := ratio_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) * ((b) ^ 2)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (b) ^ 2 ≠ 0 := by
    first | (simp_all; done) | exact fun h => kn (by linear_combination h) | exact fun h => kn
      (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination 1 * h5

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real := by
  refine ⟨by simp [Supported, rule21.heads], fun E _ => rule21_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule21] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((-1) * env "b" ^ 2) * (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule21] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem rule21_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21.conditions rule21.body rule21.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule21] at hc'
  simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule21] at hv ⊢
      try grind,
      (varies_trinomial (0) (b := ((-1) * (env "c")) * ((env "b"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2)⁻¹) (by
      slope_values [rule21] at hc
      grind) t).congr fun v => by
      slope_values [rule21] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule21.heads]) rule21_cut (.inl rfl)
    fun E => rule21_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule21]))

theorem listRule13_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule13.conditions listRule13.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))
        (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul
        (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))
        (.pow (.pow (.var "b") (.int 2)) (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule13.conditions F' listRule13.result listRule13.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule13] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((-1) * b ^ 2) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((-1) * b ^ 2) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((b * x) + (c * (x) ^ 2))) * ((b) ^ 2)⁻¹) =
      (((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((b * x) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((b * x) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((b * x) + (c * (x) ^ 2))) (p) * (P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p))⁻¹ * P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p) = P.pow
      (((b * x) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := ratio_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) * ((b) ^ 2)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (b) ^ 2 ≠ 0 := by
    first | (simp_all; done) | exact fun h => kn (by linear_combination h) | exact fun h => kn
      (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination 1 * h5

theorem listRule13_v2fractional_real : CRule.HoldsFX listRule13.heads listRule13 .real := by
  refine ⟨by simp [Supported, listRule13.heads], fun E _ => listRule13_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule13] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((-1) * env "b" ^ 2) * (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [listRule13] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

theorem listRule13_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule13.conditions listRule13.body listRule13.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule13] at hc'
  simp only [listRule13, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule13] at hv ⊢
      try grind,
      (varies_trinomial (0) (b := ((-1) * (env "c")) * ((env "b"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2)⁻¹) (by
      slope_values [listRule13] at hc
      grind) t).congr fun v => by
      slope_values [listRule13] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule13_v2fractional_complex : CRule.HoldsFX listRule13.heads listRule13 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule13.heads]) listRule13_cut
      (.inl rfl)
    fun E => listRule13_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule13]))

end OSR.Rubi.S1_2_1_1
