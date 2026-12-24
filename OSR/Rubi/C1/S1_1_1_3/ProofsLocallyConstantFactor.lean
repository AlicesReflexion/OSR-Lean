module

public import OSR.Rubi.C1.S1_1_1_3.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.NoCommonDomain

@[expose] public section

/-!
# Rubi section 1.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule59_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule59.conditions rule59.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" rule59.conditions F' rule59.result rule59.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule59] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real := by
  refine ⟨by simp [Supported, rule59.heads], fun E _ => rule59_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule59] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : (PowerExt.realWith E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem rule59_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule59.conditions rule59.body rule59.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule59] at hc'
  simp only [rule59, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [rule59])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule59.heads]) rule59_cut (.inl rfl)
    fun E => rule59_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule59]))

theorem listRule51_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule51.conditions listRule51.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    AntiderivRecHoldsF I P "x" listRule51.conditions F' listRule51.result listRule51.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule51] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : P.powDefined (a + (b * x)) m := by grind
  have h2 : P.powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem listRule51_v2fractional_real : CRule.HoldsFX listRule51.heads listRule51 .real := by
  refine ⟨by simp [Supported, listRule51.heads], fun E _ => listRule51_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule51] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m, env "n" =
      n, env "p" = p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc
  obtain rfl : m = n := q2.symm
  have h1 : (PowerExt.realWith E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExt.realWith E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  exact defined_of_eq_product h1 h2 e0

theorem listRule51_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule51.conditions listRule51.body listRule51.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule51] at hc'
  simp only [listRule51, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [listRule51])

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule51_v2fractional_complex : CRule.HoldsFX listRule51.heads listRule51 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule51.heads]) listRule51_cut
      (.inl rfl)
    fun E => listRule51_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule51]))

theorem rule36_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule36.conditions rule36.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule36.conditions F' rule36.result rule36.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule36] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (((c * f) + ((-1) * d * e)) * (f)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : f ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((c * f) + ((-1) * d * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * f) * (c + (d * x))) * (((d * e) + (((-1) * c) * f)))⁻¹) =
      (((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹
      * (I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2)⁻¹ =
      (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * 1)) (v' := ((((-1) * f) * (d * 1)) *
      (((d * e) + (((-1) * c) * f)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((d * e) + (((-1) * c) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * x)))⁻¹ * (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5)

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real := by
  refine ⟨by simp [Supported, rule36.heads], fun E _ => rule36_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule36] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule36] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule36_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule36.conditions rule36.body rule36.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule36] at hc'
  simp only [rule36, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule36] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [rule36] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rule36] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule36.heads]) rule36_cut (.inl rfl)
    fun E => rule36_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule36]))

theorem rule38_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule38.conditions rule38.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule38.conditions F' rule38.result rule38.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule38] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (((c * f) + ((-1) * d * e)) * (f)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : f ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((c * f) + ((-1) * d * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * f) * (c + (d * x))) * (((d * e) + (((-1) * c) * f)))⁻¹) =
      (((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹
      * (I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2)⁻¹ =
      (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * 1)) (v' := ((((-1) * f) * (d * 1)) *
      (((d * e) + (((-1) * c) * f)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((d * e) + (((-1) * c) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * x)))⁻¹ * (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5)

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real := by
  refine ⟨by simp [Supported, rule38.heads], fun E _ => rule38_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule38] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule38] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule38_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule38.conditions rule38.body rule38.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule38] at hc'
  simp only [rule38, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule38] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [rule38] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rule38] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule38.heads]) rule38_cut (.inl rfl)
    fun E => rule38_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule38]))

theorem rule40_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule40.conditions rule40.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" rule40.conditions F' rule40.result rule40.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule40] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain q1 := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * x) = ((-1)) * ((((-1) * b) * x)) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((b * x)) 2 := by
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
  have h5 : I.root ((((-1) * b) * x)) 2 * (I.root ((b * x)) 2)⁻¹ * (I.root ((((-1) * b) * x)) 2)⁻¹ =
      (I.root ((b * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * 1)) (v' := (((-1) * b) * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (I.root ((e + (f * x))) 2) * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem rule40_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule40.conditions rule40.body rule40.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule40] at hc'
  simp only [rule40, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule40] at hv ⊢,
      (((Varies.var t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rule40] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [rule40] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule40.heads]) rule40_cut (.inl rfl)
    fun E => rule40_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule40]))

theorem rule53_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule53.conditions rule53.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule53.conditions F' rule53.result rule53.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule53] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * d) + (b * c)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * d) + (b * c)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) =
      (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹ *
      (I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2)⁻¹ = (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * 1)) (v' := ((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((e + (f * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5)

theorem rule53_v2fractional_real : CRule.HoldsFX rule53.heads rule53 .real := by
  refine ⟨by simp [Supported, rule53.heads], fun E _ => rule53_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule53] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "d") + (env "b" * env "c")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule53] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem rule53_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule53.conditions rule53.body rule53.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule53] at hc'
  simp only [rule53, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule53] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := ((env "b") * (env "d")) *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by
      slope_values [rule53] at hc
      grind)).const_add ((((env "b") * (env "c")) * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹))).congr fun v => by
      slope_values [rule53] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule53.heads]) rule53_cut (.inl rfl)
    fun E => rule53_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule53]))

theorem rule54_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule54.conditions rule54.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule54.conditions F' rule54.result rule54.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule54] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * f) + (b * e)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * f) + (b * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) =
      (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e + (f * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e + (f * x))) 2 := by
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
  have h5 : I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2 * (I.root ((e + (f * x))) 2)⁻¹ *
      (I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2)⁻¹ = (I.root ((e + (f * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (f * 1)) (v' := ((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem rule54_v2fractional_real : CRule.HoldsFX rule54.heads rule54 .real := by
  refine ⟨by simp [Supported, rule54.heads], fun E _ => rule54_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule54] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "f") + (env "b" * env "e")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule54] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e + (f * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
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
      (((Varies.var t).const_mul (c := ((env "b") * (env "f")) *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by
      slope_values [rule54] at hc
      grind)).const_add ((((env "b") * (env "e")) * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [rule54] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule54.heads]) rule54_cut (.inl rfl)
    fun E => rule54_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule54]))

theorem listRule33_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule33.conditions listRule33.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule33.conditions F' listRule33.result listRule33.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule33] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (((c * f) + ((-1) * d * e)) * (f)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : f ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((c * f) + ((-1) * d * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * f) * (c + (d * x))) * (((d * e) + (((-1) * c) * f)))⁻¹) =
      (((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹
      * (I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2)⁻¹ =
      (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * 1)) (v' := ((((-1) * f) * (d * 1)) *
      (((d * e) + (((-1) * c) * f)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((d * e) + (((-1) * c) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * x)))⁻¹ * (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((1 * (4)⁻¹)))⁻¹ * h5)

theorem listRule33_v2fractional_real : CRule.HoldsFX listRule33.heads listRule33 .real := by
  refine ⟨by simp [Supported, listRule33.heads], fun E _ => listRule33_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule33] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule33] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem listRule33_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule33.conditions listRule33.body listRule33.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule33] at hc'
  simp only [listRule33, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule33] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [listRule33] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [listRule33] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule33_v2fractional_complex : CRule.HoldsFX listRule33.heads listRule33 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule33.heads]) listRule33_cut
      (.inl rfl)
    fun E => listRule33_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule33]))

theorem listRule35_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule35.conditions listRule35.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))
        (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f"))
        (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule35.conditions F' listRule35.result listRule35.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule35] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (((c * f) + ((-1) * d * e)) * (f)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : f ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((c * f) + ((-1) * d * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * f) * (c + (d * x))) * (((d * e) + (((-1) * c) * f)))⁻¹) =
      (((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹
      * (I.root ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) 2)⁻¹ =
      (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * 1)) (v' := ((((-1) * f) * (d * 1)) *
      (((d * e) + (((-1) * c) * f)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((d * e) + (((-1) * c) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * ((a + (b * x)))⁻¹ * (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((a + (b * x)))⁻¹ *
            (P.pow ((e + (f * x))) ((3 * (4)⁻¹)))⁻¹ * h5)

theorem listRule35_v2fractional_real : CRule.HoldsFX listRule35.heads listRule35 .real := by
  refine ⟨by simp [Supported, listRule35.heads], fun E _ => listRule35_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule35] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < ((env "c" * env "f") + ((-1) * env "d" * env "e")) *
      (env "f")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule35] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = (((c * f) + ((-1) * d * e)) * (f)⁻¹) *
      ((((((-1) * c) * f) * (((d * e) + (((-1) * c) * f)))⁻¹) +
      (((((-1) * d) * f) * x) * (((d * e) + (((-1) * c) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem listRule35_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule35.conditions listRule35.body listRule35.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule35] at hc'
  simp only [listRule35, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule35] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (((-1) * (env "d")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹) (by
      slope_values [listRule35] at hc
      grind)).const_add (((((-1) * (env "c")) * (env "f")) *
        ((((env "d") * (env "e")) + (((-1) * (env "c")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [listRule35] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule35_v2fractional_complex : CRule.HoldsFX listRule35.heads listRule35 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule35.heads]) listRule35_cut
      (.inl rfl)
    fun E => listRule35_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule35]))

theorem listRule37_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule37.conditions listRule37.body F'
      [((.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")), (.pow (.int 2) (.int (-1))))])
        :
    AntiderivRecHoldsF I P "x" listRule37.conditions F' listRule37.result listRule37.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule37] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain q1 := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (b * x) = ((-1)) * ((((-1) * b) * x)) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (b * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((b * x)) 2 := by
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
  have h5 : I.root ((((-1) * b) * x)) 2 * (I.root ((b * x)) 2)⁻¹ * (I.root ((((-1) * b) * x)) 2)⁻¹ =
      (I.root ((b * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (b * 1)) (v' := (((-1) * b) * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (I.root ((e + (f * x))) 2) * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (I.root ((e + (f * x))) 2) *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem listRule37_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule37.conditions listRule37.body listRule37.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule37] at hc'
  simp only [listRule37, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule37] at hv ⊢,
      (((Varies.var t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [listRule37] at hc
      grind)).const_add (0)).congr fun v => by
      slope_values [listRule37] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule37_v2fractional_complex : CRule.HoldsFX listRule37.heads listRule37 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule37.heads]) listRule37_cut
      (.inl rfl)
    fun E => listRule37_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule37]))

theorem listRule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule47.conditions listRule47.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule47.conditions F' listRule47.result listRule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule47] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * d) + (b * c)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * d) + (b * c)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) =
      (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (c + (d * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((c + (d * x))) 2 := by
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
  have h5 : I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2 * (I.root ((c + (d * x))) 2)⁻¹ *
      (I.root ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹))) 2)⁻¹ = (I.root ((c + (d * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (d * 1)) (v' := ((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((e + (f * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((e + (f * x))) 2)⁻¹ * h5)

theorem listRule47_v2fractional_real : CRule.HoldsFX listRule47.heads listRule47 .real := by
  refine ⟨by simp [Supported, listRule47.heads], fun E _ => listRule47_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule47] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "d") + (env "b" * env "c")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule47] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (c + (d * x)) = ((((-1) * a * d) + (b * c)) * (b)⁻¹) *
      ((((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) + (((b * d) * x) *
      (((b * c) + (((-1) * a) * d)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem listRule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule47.conditions listRule47.body listRule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule47] at hc'
  simp only [listRule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule47] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := ((env "b") * (env "d")) *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by
      slope_values [listRule47] at hc
      grind)).const_add ((((env "b") * (env "c")) * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹))).congr fun v => by
      slope_values [listRule47] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule47_v2fractional_complex : CRule.HoldsFX listRule47.heads listRule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule47.heads]) listRule47_cut
      (.inl rfl)
    fun E => listRule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule47]))

theorem listRule48_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule48.conditions listRule48.body F'
      [((.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))
        (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "x"))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1))))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule48.conditions F' listRule48.result listRule48.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule48] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : ((((-1) * a * f) + (b * e)) * (b)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : b ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : (((-1) * a * f) + (b * e)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) =
      (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e + (f * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e + (f * x))) 2 := by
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
  have h5 : I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2 * (I.root ((e + (f * x))) 2)⁻¹ *
      (I.root ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹))) 2)⁻¹ = (I.root ((e + (f * x))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (f * 1)) (v' := ((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹))
      u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ * (I.root ((c + (d * x))) 2)⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * (I.root ((a + (b * x))) 2)⁻¹ *
            (I.root ((c + (d * x))) 2)⁻¹ * h5)

theorem listRule48_v2fractional_real : CRule.HoldsFX listRule48.heads listRule48 .real := by
  refine ⟨by simp [Supported, listRule48.heads], fun E _ => listRule48_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule48] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((-1) * env "a" * env "f") + (env "b" * env "e")) *
      (env "b")⁻¹ := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule48] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (e + (f * x)) = ((((-1) * a * f) + (b * e)) * (b)⁻¹) *
      ((((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) + (((b * f) * x) *
      (((b * e) + (((-1) * a) * f)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e + (f * x)) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem listRule48_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule48.conditions listRule48.body listRule48.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule48] at hc'
  simp only [listRule48, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule48] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := ((env "b") * (env "f")) *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by
      slope_values [listRule48] at hc
      grind)).const_add ((((env "b") * (env "e")) * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹))).congr fun v => by
      slope_values [listRule48] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule48_v2fractional_complex : CRule.HoldsFX listRule48.heads listRule48 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule48.heads]) listRule48_cut
      (.inl rfl)
    fun E => listRule48_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule48]))

theorem rule41_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule41.conditions rule41.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule41.conditions F' rule41.result rule41.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule41] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      slope_ratio u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerValue P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      slope_ratio u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real := by
  refine ⟨by simp [Supported, rule41.heads], fun E _ => rule41_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule41] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule41] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [rule41] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    refine (NearLaws.realWith E).radicand_linear (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rule41] at hv
    exact (by grind)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rule41_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule41.conditions rule41.body rule41.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule41] at hc'
  simp only [rule41, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule41] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule41]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule41] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule41]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule41.heads]) rule41_cut (.inl rfl)
    fun E => rule41_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule41]))

theorem rule45_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule45.conditions rule45.body F'
      [((.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .mul (.app2 .mul (.var "b")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule45.conditions F' rule45.result rule45.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule45] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have oh0 : (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹)) =
      ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have oh1 : (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹)) =
      ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh1]
  have dv00 : P.powDefined (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹) := by
      grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹) := by
      grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (((b * e) + (((-1) * a) * f)) * (b)⁻¹) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD1; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((e + (f * x))) * b * (b)⁻¹) * h - ((e + (f * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u00 : PowerValue P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹))⁻¹ := slope_ratio u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (((b * c) + (((-1) * a) * d)) * (b)⁻¹) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD0; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((c + (d * x))) * b * (b)⁻¹) * h - ((c + (d * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u10 : PowerValue P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹))⁻¹ := slope_ratio u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    generalize ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) = v0b at *
    generalize ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) = v1b at *
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try generalize I.root u1b 2 = yv3 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real := by
  refine ⟨by simp [Supported, rule45.heads], fun E _ => rule45_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule45] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "d") + (env "b" * env "c"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule45] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "f") + (env "b" * env "e"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [rule45] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    refine (NearLaws.realWith E).radicand_linear (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rule45] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have e0 : (c + (d * x)) = ((((((-1) * a) * d) + (b * c)) * (b)⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = ((((((-1) * a) * f) + (b * e)) * (b)⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rule45_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule45.conditions rule45.body rule45.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule45] at hc'
  simp only [rule45, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule45] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "b") * (env "d") *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "c") * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹)).congr fun v => by
      slope_values [rule45]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule45] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "b") * (env "f") *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "e") * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹)).congr fun v => by
      slope_values [rule45]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule45.heads]) rule45_cut (.inl rfl)
    fun E => rule45_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule45]))

theorem rule48_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule48.conditions rule48.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule48.conditions F' rule48.result rule48.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule48] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u0n : (c + (d * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      slope_ratio u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u1n : (e + (f * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerValue P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      slope_ratio u1n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real := by
  refine ⟨by simp [Supported, rule48.heads], fun E _ => rule48_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule48] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [rule48] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [rule48] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u1 : (e + (f * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rule48_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule48.conditions rule48.body rule48.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule48] at hc'
  simp only [rule48, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule48] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule48]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule48] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rule48]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule48.heads]) rule48_cut (.inl rfl)
    fun E => rule48_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule48]))

theorem listRule38_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule38.conditions listRule38.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule38.conditions F' listRule38.result listRule38.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule38] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      slope_ratio u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerValue P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      slope_ratio u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule38_v2fractional_real : CRule.HoldsFX listRule38.heads listRule38 .real := by
  refine ⟨by simp [Supported, listRule38.heads], fun E _ => listRule38_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule38] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule38] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [listRule38] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    refine (NearLaws.realWith E).radicand_linear (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [listRule38] at hv
    exact (by grind)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u1) hk1 e1

theorem listRule38_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule38.conditions listRule38.body listRule38.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule38] at hc'
  simp only [listRule38, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule38] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule38]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule38] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule38]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule38_v2fractional_complex : CRule.HoldsFX listRule38.heads listRule38 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule38.heads]) listRule38_cut
      (.inl rfl)
    fun E => listRule38_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule38]))

theorem listRule40_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule40.conditions listRule40.body F'
      [((.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .mul (.app2 .mul (.var "b")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule40.conditions F' listRule40.result listRule40.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule40] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have oh0 : (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹)) =
      ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have oh1 : (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹)) =
      ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh1]
  have dv00 : P.powDefined (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹) := by
      grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹) := by
      grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (((b * e) + (((-1) * a) * f)) * (b)⁻¹) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD1; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((e + (f * x))) * b * (b)⁻¹) * h - ((e + (f * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u00 : PowerValue P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹))⁻¹ := slope_ratio u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (((b * c) + (((-1) * a) * d)) * (b)⁻¹) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD0; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((c + (d * x))) * b * (b)⁻¹) * h - ((c + (d * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u10 : PowerValue P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹))⁻¹ := slope_ratio u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    generalize ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) = v0b at *
    generalize ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) = v1b at *
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try generalize I.root u1b 2 = yv3 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule40_v2fractional_real : CRule.HoldsFX listRule40.heads listRule40 .real := by
  refine ⟨by simp [Supported, listRule40.heads], fun E _ => listRule40_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule40] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "d") + (env "b" * env "c"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule40] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "f") + (env "b" * env "e"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [listRule40] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    refine (NearLaws.realWith E).radicand_linear (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [listRule40] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have e0 : (c + (d * x)) = ((((((-1) * a) * d) + (b * c)) * (b)⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = ((((((-1) * a) * f) + (b * e)) * (b)⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u1) hk1 e1

theorem listRule40_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule40.conditions listRule40.body listRule40.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule40] at hc'
  simp only [listRule40, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule40] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "b") * (env "d") *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "c") * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹)).congr fun v => by
      slope_values [listRule40]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule40] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "b") * (env "f") *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "e") * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹)).congr fun v => by
      slope_values [listRule40]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule40_v2fractional_complex : CRule.HoldsFX listRule40.heads listRule40 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule40.heads]) listRule40_cut
      (.inl rfl)
    fun E => listRule40_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule40]))

theorem listRule43_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule43.conditions listRule43.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule43.conditions F' listRule43.result listRule43.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule43] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerValue P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u0n : (c + (d * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      slope_ratio u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u1n : (e + (f * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerValue P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      slope_ratio u1n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule43_v2fractional_real : CRule.HoldsFX listRule43.heads listRule43 .real := by
  refine ⟨by simp [Supported, listRule43.heads], fun E _ => listRule43_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule43] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule43] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := positive_of_defined q3
      slope_values [listRule43] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u1 : (e + (f * x)) ≠ 0 := by first | exact L.of_root_ne (by grind) (by grind) | grind
  refine ⟨?_, ?_⟩
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact defined_of_mul_or (L.root_pow _ _ (by grind) u1) hk1 e1

theorem listRule43_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule43.conditions listRule43.body listRule43.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule43] at hc'
  simp only [listRule43, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule43] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule43]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule43] at hv ⊢
      grind,
      (((Varies.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule43]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule43_v2fractional_complex : CRule.HoldsFX listRule43.heads listRule43 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule43.heads]) listRule43_cut
      (.inl rfl)
    fun E => listRule43_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule43]))

/-- The integrand needs `b x > 0`, and the result has a root of `-b x`. -/
theorem rule40_no_common_real_domain : rule40.NoCommonRealDomain rule40.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rule40])]; simp [rule40]
  have hx : w "x" = v := by rw [hw "x" (by simp [rule40])]; simp [rule40]
  simp only [rule40] at hF hR
  simp only [DefinedF, evalF, hb, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR
  simp [Interp.real, Interp.withExt] at hF hR
  have h0 : env "b" * v = 0 := le_antisymm hR.1.2 hR.2.1.2
  simp [h0] at hF

/-- The integrand needs `b x > 0`, and the result has a root of `-b x`. -/
theorem listRule37_no_common_real_domain : listRule37.NoCommonRealDomain listRule37.heads := by
  refine CRule.noCommonRealDomain_of fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [listRule37])]; simp [listRule37]
  have hx : w "x" = v := by rw [hw "x" (by simp [listRule37])]; simp [listRule37]
  simp only [listRule37] at hF hR
  simp only [DefinedF, evalF, hb, hx, ↓evalF_neg_one, ↓definedF_neg_one] at hF hR
  simp [Interp.real, Interp.withExt] at hF hR
  have h0 : env "b" * v = 0 := le_antisymm hR.1.2 hR.2.1.2
  simp [h0] at hF

end OSR.Rubi.S1_1_1_3
