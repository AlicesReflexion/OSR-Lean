module

public import OSR.Rubi.C1.S1_2_1_3List.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_3List

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem listRule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule47.conditions listRule47.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule47.conditions F' listRule47.result listRule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule47] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨hm, q, q2, ⟨_, j, hj⟩, hc⟩ := hc
  subst hm
  obtain ⟨h1, h2⟩ := hF
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (m + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem listRule47_v2fractional_real : CRule.HoldsFX listRule47.heads listRule47 .real := by
  refine ⟨by simp [Supported, listRule47.heads], fun E _ => listRule47_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule47] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  obtain ⟨hm, q, q2, -⟩ := hc
  obtain ⟨h1, h2⟩ := hx
  subst hm
  exact defined_of_eq_product h1 h2 (by linear_combination (-x) * q - x ^ 2 * q2)

theorem listRule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule47.conditions listRule47.body listRule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule47] at hc'
  simp only [listRule47, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact varies_moves _ hc (by decide) (.of_forall fun v => by slope_values [listRule47])

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule47_v2fractional_complex : CRule.HoldsFX listRule47.heads listRule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule47.heads]) listRule47_cut
      (.inl rfl)
    fun E => listRule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule47]))

theorem listRule8_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule8.conditions listRule8.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule8.conditions F' listRule8.result listRule8.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule8] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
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
  · linear_combination (P.pow ((d + (e * x))) (m)) * ((f + (g * x))) * h5

theorem listRule8_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule8.conditions listRule8.body listRule8.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule8] at hc'
  simp only [listRule8, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule8] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [listRule8]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule8_v2fractional_complex : CRule.HoldsFX listRule8.heads listRule8 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule8.heads]) listRule8_cut (.inl rfl)
    fun E => listRule8_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [listRule8]))

theorem listRule79_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule79.conditions listRule79.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule79.conditions F' listRule79.result listRule79.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule79] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (e : 𝕜) ≠ 0 := by simp_all
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (e * x) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((e * x)) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne ru u0
  have rv0 := L.root_ne rv v0
  have h5 : I.root (x) 2 * (I.root ((e * x)) 2)⁻¹ * (I.root (x) 2)⁻¹ = (I.root ((e * x)) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := ratio_slope (u' := (e * 1)) (v' := 1) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first | linear_combination ((f + (g * x))) * (I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)⁻¹ * h5
      |
      linear_combination (norm := (ring_nf; done)) ((f + (g * x))) *
        (I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)⁻¹ * h5 |
      (simp only [mul_inv]; linear_combination ((f + (g * x))) *
        (I.root (((a + (b * x)) + (c * (x) ^ 2))) 2)⁻¹ * h5)

theorem listRule79_v2fractional_real : CRule.HoldsFX listRule79.heads listRule79 .real := by
  refine ⟨by simp [Supported, listRule79.heads], fun E _ => listRule79_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule79] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2⟩ := hc
    exact .inr (by
      have h := positive_of_defined q1
      slope_values [listRule79] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨q1, q2⟩ := hc
  have e0 : (e * x) = (e) * (x) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (e * x) ≠ 0 := L.of_root_ne (by grind) (by grind)
  exact defined_of_mul_or (L.root_pow _ _ (by grind) u0) hk e0

theorem listRule79_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule79.conditions listRule79.body listRule79.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule79] at hc'
  simp only [listRule79, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule79] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule79] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule79_v2fractional_complex : CRule.HoldsFX listRule79.heads listRule79 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule79.heads]) listRule79_cut
      (.inl rfl)
    fun E => listRule79_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule79]))

end OSR.Rubi.S1_2_1_3List
