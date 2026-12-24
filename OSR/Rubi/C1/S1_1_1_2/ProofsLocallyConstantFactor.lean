module

public import OSR.Rubi.C1.S1_1_1_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule12_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule12.conditions rule12.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule12.conditions F' rule12.result rule12.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule12] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real := by
  refine ⟨by simp [Supported, rule12.heads], fun E _ => rule12_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule12] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExt.realWith E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule12_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule12.conditions rule12.body rule12.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule12] at hc'
  simp only [rule12, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [rule12])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule12.heads]) rule12_cut (.inl rfl)
    fun E => rule12_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule12]))

theorem rule3_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule3.conditions rule3.body F'
      [((.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule3.conditions F' rule3.result rule3.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule3] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "u" =
      u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (b * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : b ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (a + (b * x)) = (b * (d)⁻¹) * ((c + (d * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * x)) m := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((a + (b * x))) (m) * (P.pow ((c + (d * x))) (m))⁻¹ * P.pow ((c + (d * x))) (m) =
      P.pow ((a + (b * x))) (m) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := ratio_slope (u' := (b * 1)) (v' := (d * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((c + (d * x))) (m) (n) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination m * l
  · rw [g0']; linear_combination (u) * (P.pow ((c + (d * x))) (n)) * h5

theorem rule3_v2fractional_real : CRule.HoldsFX rule3.heads rule3 .real := by
  refine ⟨by simp [Supported, rule3.heads], fun E _ => rule3_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule3] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "m" : ℝ) = j) ∨ 0 < env "b" * (env "d")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact q2.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule3] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "u" =
      u at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (a + (b * x)) = (b * (d)⁻¹) * ((c + (d * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact defined_of_mul_or (by grind) hk e0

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
      (((Varies.var t).const_mul (c := (env "d")) (by
      slope_values [rule3] at hc
      grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rule3] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule3.heads]) rule3_cut (.inl rfl)
    fun E => rule3_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule3]))

theorem listRule24_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule24.conditions listRule24.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c"))
        (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.var "a") (.var "d"))) (.var "x")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" listRule24.conditions F' listRule24.result listRule24.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule24] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (a * c + (b * c + a * d) * x + b * d * x ^ 2) m := hz
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = 1 * (a + b * x) * (c + d * x) := by
    linear_combination 0
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := slope_of_product (u' := b * c + a * d + b * d * (2 * x ^ 1)) (v' := b) (w' := d) v0 u0
      w0 ev (by
      linear_combination 0)
    linear_combination -m * s
  · generalize P.pow (a * c + (b * c + a * d) * x + b * d * x ^ 2) m = y1 at *
    field_simp

theorem listRule24_v2fractional_real : CRule.HoldsFX listRule24.heads listRule24 .real := by
  refine ⟨by simp [Supported, listRule24.heads], fun E _ => listRule24_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule24] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination 0
  rw [ev]
  exact defined_mul (E := E) (show (PowerExt.realWith E).powDefined (a + b * x) m by grind)
    (show (PowerExt.realWith E).powDefined (c + d * x) m by grind)

theorem listRule24_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule24.conditions listRule24.body listRule24.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule24] at hc'
  simp only [listRule24, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule24] at hv ⊢
      try grind,
      ((varies_quadratic (b := (env "b") * (env "c") + (env "a") * (env "d"))
        (c := (env "b") * (env "d")) (.var t) (.of_forall fun v => differentiableAt_id)
        (by grind)).const_add ((env "a") * (env "c"))).congr fun v => by
      slope_values [listRule24]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule24_v2fractional_complex : CRule.HoldsFX listRule24.heads listRule24 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule24.heads]) listRule24_cut
      (.inl rfl)
    fun E => listRule24_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule24]))

theorem listRule25_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule25.conditions listRule25.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c"))
        (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.var "a") (.var "d"))) (.var "x")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" listRule25.conditions F' listRule25.result listRule25.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule25] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (a * c + (b * c + a * d) * x + b * d * x ^ 2) m := hz
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = 1 * (a + b * x) * (c + d * x) := by
    linear_combination 0
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := slope_of_product (u' := b * c + a * d + b * d * (2 * x ^ 1)) (v' := b) (w' := d) v0 u0
      w0 ev (by
      linear_combination 0)
    linear_combination -m * s
  · rw [← one_mul (a + b * x), ← ev]
    simp only [one_mul]
    generalize P.pow (a * c + (b * c + a * d) * x + b * d * x ^ 2) m = y1 at *
    field_simp

theorem listRule25_v2fractional_real : CRule.HoldsFX listRule25.heads listRule25 .real := by
  refine ⟨by simp [Supported, listRule25.heads], fun E _ => listRule25_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule25] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have ev : a * c + (b * c + a * d) * x + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination 0
  rw [ev]
  exact defined_mul (E := E) (show (PowerExt.realWith E).powDefined (a + b * x) m by grind)
    (show (PowerExt.realWith E).powDefined (c + d * x) m by grind)

theorem listRule25_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule25.conditions listRule25.body listRule25.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule25] at hc'
  simp only [listRule25, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule25] at hv ⊢
      try grind,
      ((varies_quadratic (b := (env "b") * (env "c") + (env "a") * (env "d"))
        (c := (env "b") * (env "d")) (.var t) (.of_forall fun v => differentiableAt_id)
        (by grind)).const_add ((env "a") * (env "c"))).congr fun v => by
      slope_values [listRule25]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule25_v2fractional_complex : CRule.HoldsFX listRule25.heads listRule25 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule25.heads]) listRule25_cut
      (.inl rfl)
    fun E => listRule25_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule25]))

end OSR.Rubi.S1_1_1_2
