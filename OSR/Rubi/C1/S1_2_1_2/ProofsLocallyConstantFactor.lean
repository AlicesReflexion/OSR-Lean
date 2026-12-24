module

public import OSR.Rubi.C1.S1_2_1_2.Stated2
public import OSR.Rubi.C1.S1_2_1_2.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantMonomials
public import OSR.Toolkit.LocallyConstantQuotients
public import OSR.Toolkit.LocallyConstantRatios
public import OSR.Toolkit.LocallyConstantSquares
public import OSR.Toolkit.PowerIdentities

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

theorem listRule49_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P listRule49.conditions listRule49.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
        (.var "x"))) (.pow (.var "d") (.int (-1)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule49.conditions F' listRule49.result listRule49.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule49] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  have sc1 : (a + (c * (x) ^ 2)) = a * (((1 + ((e * x) * (d)⁻¹))) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))) := by
    field_simp
    first
      | ring1
      | linear_combination (1) * q1
      | linear_combination (-1) * q1
      | linear_combination (1) * q2
      | linear_combination (-1) * q2
      | linear_combination (1) * q3
      | linear_combination (-1) * q3
      | linear_combination (1) * q4
      | linear_combination (-1) * q4
      | linear_combination (1) * q5
      | linear_combination (-1) * q5
      | linear_combination (1) * q6
      | linear_combination (-1) * q6
      | linear_combination (1) * q7
      | linear_combination (-1) * q7
      | linear_combination (1) * q8
      | linear_combination (-1) * q8
      | grind
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((e * x) * (d)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      first | ring1 | (field_simp; done) | (field_simp; ring1) | grind) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc1 (by grind) (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.combo L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.combo L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((e * x) * (d)⁻¹))) (m) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerValue.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_e : e ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((d + (((-1) * e) * x)) * (d)⁻¹) = (d * (a)⁻¹) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) :=
      by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * d * e))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)
      (P.pow (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerValue.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * e) * 1) * (d)⁻¹)) * (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ =
      (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ := slope_ratio u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (d + (((-1) * e) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((d + (((-1) * e) * x)) * (d)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * e) * 1)) * ((d + (((-1) * e) * x)))⁻¹ = (((((-1) * e) * 1) * (d)⁻¹)) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ := by
    first | (field_simp; done) | (field_simp; ring1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((d + (((-1) * e) * x)) * (d)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v0b at *
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem listRule49_v2fractional_real : CRule.HoldsFX listRule49.heads listRule49 .real := by
  refine ⟨by simp [Supported, listRule49.heads], fun E _ => listRule49_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule49] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [listRule49] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q3
  have k1 : a + c * x ^ 2 = a * ((1 + e * x * d⁻¹) * ((d + -1 * e * x) * d⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := defined_conj (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : d + e * x = d * (1 + e * x * d⁻¹) := by
    field_simp
  have hn := defined_of_mul_or (E := E) (p := m) (by grind) q2 k2
  have k3 : ((d + -1 * e * x) * d⁻¹) = d * a⁻¹ * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hV : (∃ j : ℤ, p = j) ∨ 0 < d * a⁻¹ := by
    rcases ha with h | h
    · exact .inl h
    · exact hk1.imp id fun h1 => mul_pos h1 (inv_pos.2 h)
  have hv := defined_of_mul_or (E := E) hE hV k3
  exact ⟨hn, hD, hE, hv⟩

theorem listRule49_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule49.conditions listRule49.body listRule49.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule49] at hc'
  simp only [listRule49, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule49] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "e") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule49]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule49] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := ((-1) * (env "e")) * ((env "d"))⁻¹) (by grind)).const_add
        ((env "d") * ((env "d"))⁻¹)).congr fun v => by
      slope_values [listRule49]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule49] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "c") * ((env "e"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule49]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule49_v2fractional_complex : CRule.HoldsFX listRule49.heads listRule49 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule49.heads]) listRule49_cut
      (.inl rfl)
    fun E => listRule49_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [listRule49]))

theorem listRule51_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : Bases I P listRule51.conditions listRule51.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    AntiderivRecHoldsF I P "x" listRule51.conditions F' listRule51.result listRule51.integrals := by
  refine L.slope_bases hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [listRule51] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.combo L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerValue P ((1 + ((e * x) * (d)⁻¹))) (p) (P.pow ((1 + ((e * x) * (d)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (m) := by grind
  have v01 : PowerValue P ((1 + ((e * x) * (d)⁻¹))) (m) (P.pow ((1 + ((e * x) * (d)⁻¹))) (m)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerValue.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (m + p)) (by push_cast; ring)
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerValue P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerValue.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_e : e ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (c * (x) ^ 2)) = (d) * ((1 + ((e * x) * (d)⁻¹))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) := by
    first | done | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((d * e))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerValue P ((a + (c * (x) ^ 2))) (p) (P.pow ((a + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerValue.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((c * (2 * x ^ 1 * 1))) * ((a + (c * (x) ^ 2)))⁻¹ = (((e * 1) * (d)⁻¹)) *
      ((1 + ((e * x) * (d)⁻¹)))⁻¹ + (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ :=
      slope_of_product (k := d) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((d * e))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((e * x) * (d)⁻¹)) = v0b at *
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v1b at *
    try simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v0b (m) = yv1 at *
    try generalize P.pow v1b (p) = yv2 at *
    try generalize P.pow u0b (p) = yv3 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem listRule51_v2fractional_real : CRule.HoldsFX listRule51.heads listRule51 .real := by
  refine ⟨by simp [Supported, listRule51.heads], fun E _ => listRule51_holdsF (Laws.realWith E)
      (PowerIdentities.realWith E)
    (bases_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := Laws.realWith E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [listRule51] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q3.imp id fun h => (by
      have h := positive_of_defined h
      slope_values [listRule51] at h
      exact h)
  have hk2 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "m" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := positive_of_defined h
      slope_values [listRule51] at h
      exact h) id
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have hQ : (PowerExt.realWith E).powDefined (a + c * x ^ 2) p := by grind
  have hU : (PowerExt.realWith E).powDefined (d + e * x) m := by grind
  have k1 : a + c * x ^ 2 = d * ((1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have k2 : d + e * x = d * (1 + e * x * d⁻¹) := by
    field_simp
  have k3 : (1 + e * x * d⁻¹) + d * a⁻¹ * (a * d⁻¹ + c * x * e⁻¹) = 2 := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hn := defined_of_mul_or (E := E) (p := m) hU q2 k2
  have hz : ∀ j : ℤ, p = j → (PowerExt.realWith E).powDefined (1 + e * x * d⁻¹) p ∧
      (PowerExt.realWith E).powDefined (a * d⁻¹ + c * x * e⁻¹) p := fun j hj => by
    have h0 := right_ne_zero_of_mul (k1 ▸ (Laws.realWith E).pow.ne_zero _ _ hQ)
    exact ⟨.inr ⟨left_ne_zero_of_mul h0, j, hj⟩, .inr ⟨right_ne_zero_of_mul h0, j, hj⟩⟩
  have hDV : (PowerExt.realWith E).powDefined (1 + e * x * d⁻¹) p ∧ (PowerExt.realWith E).powDefined
      (a * d⁻¹ + c * x * e⁻¹) p := by
    rcases hQ with h | ⟨-, j, hj⟩
    · rcases hk1 with ⟨j, hj⟩ | c0
      · exact hz j hj
      · rcases mul_pos_iff.1 ((mul_pos_iff_of_pos_left c0).1 (k1 ▸ h)) with ⟨u, v⟩ | ⟨u, v⟩
        · exact ⟨.inl u, .inl v⟩
        · rcases hk2 with ⟨j, hj⟩ | a0 | h2
          · exact hz j hj
          · have := mul_neg_of_pos_of_neg (mul_pos c0 (inv_pos.2 a0)) v
            linarith
          · rcases hU with h3 | ⟨-, h3⟩
            · have := mul_neg_of_pos_of_neg c0 u
              linarith
            · exact absurd h3 h2
    · exact hz j hj
  exact ⟨hn, hDV.1, hDV.2⟩

theorem listRule51_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    listRule51.conditions listRule51.body listRule51.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [listRule51] at hc'
  simp only [listRule51, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule51] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "e") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [listRule51]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [listRule51] at hv ⊢
      try grind,
      (((Varies.var t).const_mul (c := (env "c") * ((env "e"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [listRule51]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem listRule51_v2fractional_complex : CRule.HoldsFX listRule51.heads listRule51 .complex :=
  holdsFX_bases ⟨rfl, rfl, rfl, rfl⟩ (by simp [Supported, listRule51.heads]) listRule51_cut
      (.inl rfl)
    fun E => listRule51_holdsF (Laws.complexWith E) (PowerIdentities.complexWith E)
      (bases_complex E _ _ _ _ _ (by simp [listRule51]))

end OSR.Rubi.S1_2_1_2
