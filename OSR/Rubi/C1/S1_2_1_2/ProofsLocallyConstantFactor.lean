module

public import OSR.Rubi.C1.S1_2_1_2.Stated2
public import OSR.Rubi.C1.S1_2_1_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`Laws.slope_rule`).
-/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule4_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rule4] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.square_factor (p := p) (K := K) (by grind) (by
    obtain ⟨_, ⟨n, h⟩, hr⟩ := hc
    exact ⟨n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rule4_v2fractional_real : CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (Laws.realWith E)⟩

theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨by simp [Supported, rule4.heads], fun E _ => rule4_holdsF (Laws.complexWith E)⟩

theorem listRule18_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule18.conditions listRule18.body listRule18.result
      listRule18.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [listRule18] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * x)) + (c * (x) ^ 2)) = (((b * (2)⁻¹) + (c * x))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.square_factor (p := p) (K := K) (by grind) (by
    obtain ⟨_, _, _, ⟨n, h⟩, hr⟩ := hc
    exact ⟨n + 1, by push_cast; grind⟩) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem listRule18_v2fractional_real : CRule.HoldsFX listRule18.heads listRule18 .real :=
  ⟨by simp [Supported, listRule18.heads], fun E _ => listRule18_holdsF (Laws.realWith E)⟩

theorem listRule18_v2fractional_complex : CRule.HoldsFX listRule18.heads listRule18 .complex :=
  ⟨by simp [Supported, listRule18.heads], fun E _ => listRule18_holdsF (Laws.complexWith E)⟩

theorem rule59_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule59.conditions rule59.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
        (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int 3)))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule59.conditions F' rule59.result rule59.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule59] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨q, q2, ⟨i, hi⟩, _, _, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨h1', h2⟩ := hF
  have u0' := L.pow.ne_zero _ _ h1'
  have h1 : P.powDefined (d + e * x) p := by
    have := L.pow.shift_defined _ _ (1 - i) h1'
    rwa [show m + ((1 - i : ℤ) : 𝕜) = p by push_cast; linear_combination hi] at this
  have h6 := L.pow.pow_add_int (d + e * x) p (i - 1) u0'
  rw [show p + ((i - 1 : ℤ) : 𝕜) = m by push_cast; linear_combination -hi] at h6
  have h7 : P.powDefined (d + e * x) (m + -1 * p) ∧ P.pow (d + e * x) (m + -1 * p) =
      (d + e * x) ^ (i - 1) := by
    rw [show m + -1 * p = ((i - 1 : ℤ) : 𝕜) by push_cast; linear_combination hi]
    exact ⟨L.pow.int_defined _ _ u0', L.pow.pow_int _ _⟩
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.product_split (K := K) hj h1 h2 hz e0
  have l := product_slope (p + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rule59_v2fractional_real : CRule.HoldsFX rule59.heads rule59 .real := by
  refine ⟨by simp [Supported, rule59.heads], fun E _ => rule59_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule59] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  obtain ⟨q, q2, ⟨i, hi⟩, -⟩ := hc
  have h1 := L.pow.shift_defined _ _ (1 - i) hx.1
  rw [show m + ((1 - i : ℤ) : ℝ) = p by push_cast; linear_combination hi] at h1
  exact defined_of_eq_product h1 hx.2 (by linear_combination (-x) * q - x ^ 2 * q2)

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

theorem rule5_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule5.conditions rule5.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" rule5.conditions F' rule5.result rule5.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule5] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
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
  · linear_combination (P.pow ((d + (e * x))) (m)) * h5

theorem rule5_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule5.conditions rule5.body rule5.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule5] at hc'
  simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule5] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [rule5]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule5.heads]) rule5_cut (.inl rfl)
    fun E => rule5_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule5]))

theorem listRule19_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule19.conditions listRule19.body F'
      [((.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x"))), (.app2 .mul (.int 2) (.var "p")))]) :
    AntiderivRecHoldsF I P "x" listRule19.conditions F' listRule19.result listRule19.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule19] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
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
  · linear_combination (P.pow ((d + (e * x))) (m)) * h5

theorem listRule19_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule19.conditions listRule19.body listRule19.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule19] at hc'
  simp only [listRule19, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [listRule19] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add (((env "b") * (2)⁻¹))).congr
        fun v => by
      slope_values [listRule19]⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem listRule19_v2fractional_complex : CRule.HoldsFX listRule19.heads listRule19 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule19.heads]) listRule19_cut
      (.inl rfl)
    fun E => listRule19_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule19]))

theorem rule82_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule82.conditions rule82.body F'
      [((.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a"))
        (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "c")) (.var "x")) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))
        (.int (-1))))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule82.conditions F' rule82.result rule82.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule82] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((4 * a * c) + ((-1) * b ^ 2)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have kp : (((b) ^ 2 + ((((-1) * 4) * a) * c))) ≠ 0 := fun h => kn (by linear_combination -h)
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹) *
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((a + (b * x)) + (c * (x) ^ 2))) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) = ((((((-1) * a) * c) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) + (((((-1) * b) * c) * x) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) + ((((-1) * (c) ^ 2) * (x) ^ 2) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * x)) + (c * (x) ^ 2))) (p) *
      (P.pow (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) (p))⁻¹ * P.pow
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) (p) = P.pow
      (((a + (b * x)) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := ratio_slope (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) *
      (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : ((b) ^ 2 + ((((-1) * 4) * a) * c)) ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination ((d + (e * x)))⁻¹ * h5

theorem rule82_v2fractional_real : CRule.HoldsFX rule82.heads rule82 .real := by
  refine ⟨by simp [Supported, rule82.heads], fun E _ => rule82_holdsF (Laws.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rule82] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < ((4 * env "a" * env "c") + ((-1) * env "b" ^ 2)) *
      (env "c")⁻¹ := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [rule82] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨q1, q2⟩ := hc
  have k0 : ((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹ ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((4 * a * c) + ((-1) * b ^ 2)) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have kp : (((b) ^ 2 + ((((-1) * 4) * a) * c))) ≠ 0 := fun h => kn (by linear_combination -h)
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (((4 * a * c) + ((-1) * b ^ 2)) * (c)⁻¹) *
      (((((((-1) * a) * c) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹) +
      (((((-1) * b) * c) * x) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹)) +
      ((((-1) * (c) ^ 2) * (x) ^ 2) * (((b) ^ 2 + ((((-1) * 4) * a) * c)))⁻¹))) := by
    rw [show ((4 * a * c) + ((-1) * b ^ 2)) = -(((b) ^ 2 + ((((-1) * 4) * a) * c))) by ring]
    generalize hD : ((b) ^ 2 + ((((-1) * 4) * a) * c)) = D at *
    field_simp
    ring
  exact defined_of_mul_or (by grind) hk e0

theorem rule82_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule82.conditions rule82.body rule82.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule82] at hc'
  simp only [rule82, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rule82] at hv ⊢
      grind,
      (varies_trinomial (((-1) * (env "a") * (env "c")) *
        ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹)
        (b := ((-1) * (env "b") * (env "c")) * ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹)
        (c := ((-1) * (env "c") ^ 2) * ((env "b") ^ 2 + (-1) * 4 * (env "a") * (env "c"))⁻¹) (by
      slope_values [rule82] at hc
      grind) t).congr fun v => by
      slope_values [rule82] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (Interp.complex.withExt E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule82_v2fractional_complex : CRule.HoldsFX rule82.heads rule82 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule82.heads]) rule82_cut (.inl rfl)
    fun E => rule82_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule82]))

theorem rule41_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule41.conditions rule41.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" rule41.conditions F' rule41.result rule41.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule41] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "p" = p at *
  have q1 := hc
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := slope_monomial u1n v00n x0 (by
    try simp only [w1]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    simp only [w1, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rule41_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule41.conditions rule41.body rule41.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule41] at hc'
  simp only [rule41, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule41] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule41]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule41] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rule41]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule41.heads]) rule41_cut (.inl rfl)
    fun E => rule41_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule41]))

theorem listRule47_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule47.conditions listRule47.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "p")),
        ((.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))), (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule47.conditions F' listRule47.result listRule47.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule47] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "m" = m, env "p" = p at *
  have q1 := hc
  have a0 : PowerValue P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerValue P x (p) (P.pow x (p)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (a0.add L a1).congr (b := (m + p)) (by push_cast; ring)
  have dv00 : P.powDefined ((b + (c * x))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((b + (c * x))) (p) (P.pow ((b + (c * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d2 := v00.1
  have e0 : (e * x) = (e) * x := by
    simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    try simp only [w1]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (p) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerValue P (((b * x) + (c * (x) ^ 2))) (p) (P.pow (((b * x) + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d4 := u10.1
  have l1 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := slope_monomial u1n v00n x0 (by
    try simp only [w1]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (b + (c * x)) = v0b at *
    simp only [w1, L.pow.pow_int, zpow_neg_one]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (p) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule47_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule47.conditions listRule47.body listRule47.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule47] at hc'
  simp only [listRule47, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule47] at hv ⊢,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule47]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule47] at hv ⊢,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [listRule47]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule47_v2fractional_complex : CRule.HoldsFX listRule47.heads listRule47 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule47.heads]) listRule47_cut
      (.inl rfl)
    fun E => listRule47_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule47]))

theorem rule77_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P rule77.conditions rule77.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" rule77.conditions F' rule77.result rule77.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rule77] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerValue P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    all_goals try generalize I.root x 2 = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := slope_monomial u0n v00n x0 (by
    try generalize I.root x 2 = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root x 2 = y0 at *
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root u0b 2 = yv1 at *
    try obtain rfl := sq0
    first | (field_simp; done) | (field_simp; ring1)

theorem rule77_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule77.conditions rule77.body rule77.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule77] at hc'
  simp only [rule77, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule77] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [rule77]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rule77] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [rule77]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rule77_v2fractional_complex : CRule.HoldsFX rule77.heads rule77 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, rule77.heads]) rule77_cut (.inl rfl)
    fun E => rule77_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _ (by simp [rule77]))

theorem listRule88_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) {F' :
    Expr}
    (hB : Bases I P listRule88.conditions listRule88.body F'
      [((.var "x"), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "b")
        (.app2 .mul (.var "c") (.var "x"))), (.pow (.int 2) (.int (-1))))]) :
    AntiderivRecHoldsF I P "x" listRule88.conditions F' listRule88.result listRule88.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule88] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨q1, q2⟩ := hc
  have dx0 : P.powDefined x (2)⁻¹ := by grind
  have x0 := L.pow.ne_zero _ _ dx0
  have rx := L.root_of_half _ _ 1 dx0 (by norm_num)
  have a0 : PowerValue P x (2)⁻¹ (I.root x 2) := ⟨dx0, L.pow_half _ x0⟩
  have na0 := a0.ne_zero L
  have dv00 : P.powDefined ((b + (c * x))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerValue P ((b + (c * x))) ((2)⁻¹) (I.root ((b + (c * x))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have e0 : ((b * x) + (c * (x) ^ 2)) = x * ((b + (c * x))) := by
    all_goals try generalize I.root x 2 = y0 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined (((b * x) + (c * (x) ^ 2))) 2 := by grind
  have u0n : ((b * x) + (c * (x) ^ 2)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerValue P (((b * x) + (c * (x) ^ 2))) ((2)⁻¹) (I.root (((b * x) + (c * (x) ^ 2))) 2)
      := ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have l0 : (((b * 1) + (c * (2 * x ^ 1 * 1)))) * (((b * x) + (c * (x) ^ 2)))⁻¹ = (1) * x⁻¹ +
      ((c * 1)) * ((b + (c * x)))⁻¹ := slope_monomial u0n v00n x0 (by
    try generalize I.root x 2 = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0
  · have sq0 := L.root_sq _ rv00
    obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * x) + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (b + (c * x)) = v0b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root x 2 = y0 at *
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root u0b 2 = yv1 at *
    try obtain rfl := sq0
    first | (field_simp; done) | (field_simp; ring1)

theorem listRule88_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule88.conditions listRule88.body listRule88.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule88] at hc'
  simp only [listRule88, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule88] at hv ⊢
      try grind,
      ((Varies.var t).const_add (0)).congr fun v => by
      slope_values [listRule88]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule88] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "c")) (by grind)).const_add ((env "b"))).congr fun v =>
        by
      slope_values [listRule88]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule88_v2fractional_complex : CRule.HoldsFX listRule88.heads listRule88 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule88.heads]) listRule88_cut
      (.inl rfl)
    fun E => listRule88_holdsF (Laws.complexWith E) (bases_complex E _ _ _ _ _
      (by simp [listRule88]))

end OSR.Rubi.S1_2_1_2
