module

public import OSR.Rubi.C1.S1_1_1_2.Stated3
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Hypergeometric2F1Range
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x)^m (c + d x)^n dx` for `λ = b/(b c - a d) > 0`: with `z = -d (a + b x)/(b c - a d)`,
`1 - z = λ (c + d x)`.

The rules with one linear base `c + d x` for exponents that are not integers: `z = -d x/c`, or
`z = 1 + d x/c` with `1 - z = λ (b x)`, `λ = -d/(b c) > 0`. -/

namespace OSR.Rubi.S1_1_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `₂F₁` of a product of powers, for an exponent that is a natural number or not an integer. -/
theorem rule49_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule49.conditions rule49.body rule49.result := by
  intro env hcs t hF
  simp [rule49, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, hb, hD, hB⟩ := hcs
  have hr := Hyp2F1Calc.BinomRange.of H (mul_ne_zero hb (inv_ne_zero hD))
    (h1.imp_right (·.2)) h2
  have hB' := H.not_nonposInt_of_or hB
  have hm1 : m + 1 ≠ 0 := Hyp2F1Calc.ne_zero_of_not_nonposInt hB'
  obtain ⟨hF1, hF2⟩ := hF
  have e2 : ∀ v, -(d * (a + b * v) * (b * c + -(a * d))⁻¹) =
      1 - b * (b * c + -(a * d))⁻¹ * (c + d * v) := fun v => by
    linear_combination mul_inv_cancel₀ hD
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  obtain ⟨d1, e1, h4⟩ := H.range_scale K A hr p2
  have hL := A.ne_zero _ _ d1
  have hA := K.hasDerivAt_comp' (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => 1 - b * (b * c + -(a * d))⁻¹ * (c + d * v))
      (-(b * (b * c + -(a * d))⁻¹ * d)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul d).const_add c).const_mul
      (b * (b * c + -(a * d))⁻¹)).const_sub 1
  obtain ⟨F', h5, h6⟩ := H.deriv (-n) (m + 1) _ hB' h4
  simp only [e2]
  rw [show m + 2 = m + 1 + 1 by ring]
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨Or.inl hD, d1⟩, Or.inl ⟨⟨hb, hm1⟩, hL⟩⟩,
    Or.inl hD, hF2.mono fun v hv => .inl ⟨rfl, hB', (H.range_scale K A hr hv).2.2⟩⟩,
    ((hA.mul_const _).fun_mul (h5.comp t hz)).congr_deriv ?_⟩
  rw [neg_neg, sub_sub_cancel, e1] at h6
  have hA0 := K.ne_zero _ _ p1
  rw [K.pow_add_one m hA0]
  have e3 := e2 t
  simp only [Function.comp]
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = L at *
  generalize P.pow (c + d * t) n = X at *
  generalize P.pow (a + b * t) m = Y at *
  generalize F (-n) (m + 1) (m + 1 + 1) (1 - b * (b * c + -(a * d))⁻¹ * (c + d * t)) = Q at *
  generalize 1 - b * (b * c + -(a * d))⁻¹ * (c + d * t) = z at *
  subst e3
  generalize (b * c + -(a * d))⁻¹ = E at *
  have h7 : Y * L⁻¹ * (m + 1)⁻¹ * ((m + 1) * (L * X)) = Y * X := by field_simp
  rw [← h7, ← h6]
  field_simp
  ring

theorem rule49_v2fractional_real : CRule.HoldsFX rule49.heads rule49 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule49_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule49.heads]) hE)⟩

theorem rule49_v2fractional_complex : CRule.HoldsFX rule49.heads rule49 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule49_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule49.heads]) hE)⟩

/-- `₂F₁` of a product of powers, for an exponent that is a natural number or not an integer. -/
theorem listRule31_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" listRule31.conditions listRule31.body listRule31.result := by
  intro env hcs t hF
  simp [listRule31, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, hb, hD, hB⟩ := hcs
  have hr := Hyp2F1Calc.BinomRange.of H (mul_ne_zero hb (inv_ne_zero hD))
    (h1.imp_right (·.2)) h2
  have hB' := H.not_nonposInt_of_or hB
  have hm1 : m + 1 ≠ 0 := Hyp2F1Calc.ne_zero_of_not_nonposInt hB'
  obtain ⟨hF1, hF2⟩ := hF
  have e2 : ∀ v, -(d * (a + b * v) * (b * c + -(a * d))⁻¹) =
      1 - b * (b * c + -(a * d))⁻¹ * (c + d * v) := fun v => by
    linear_combination mul_inv_cancel₀ hD
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  obtain ⟨d1, e1, h4⟩ := H.range_scale K A hr p2
  have hL := A.ne_zero _ _ d1
  have hA := K.hasDerivAt_comp' (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => 1 - b * (b * c + -(a * d))⁻¹ * (c + d * v))
      (-(b * (b * c + -(a * d))⁻¹ * d)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul d).const_add c).const_mul
      (b * (b * c + -(a * d))⁻¹)).const_sub 1
  obtain ⟨F', h5, h6⟩ := H.deriv (-n) (m + 1) _ hB' h4
  simp only [e2]
  rw [show m + 2 = m + 1 + 1 by ring]
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨Or.inl hD, d1⟩, Or.inl ⟨⟨hb, hm1⟩, hL⟩⟩,
    Or.inl hD, hF2.mono fun v hv => .inl ⟨rfl, hB', (H.range_scale K A hr hv).2.2⟩⟩,
    ((hA.mul_const _).fun_mul (h5.comp t hz)).congr_deriv ?_⟩
  rw [neg_neg, sub_sub_cancel, e1] at h6
  have hA0 := K.ne_zero _ _ p1
  rw [K.pow_add_one m hA0]
  have e3 := e2 t
  simp only [Function.comp]
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = L at *
  generalize P.pow (c + d * t) n = X at *
  generalize P.pow (a + b * t) m = Y at *
  generalize F (-n) (m + 1) (m + 1 + 1) (1 - b * (b * c + -(a * d))⁻¹ * (c + d * t)) = Q at *
  generalize 1 - b * (b * c + -(a * d))⁻¹ * (c + d * t) = z at *
  subst e3
  generalize (b * c + -(a * d))⁻¹ = E at *
  have h7 : Y * L⁻¹ * (m + 1)⁻¹ * ((m + 1) * (L * X)) = Y * X := by field_simp
  rw [← h7, ← h6]
  field_simp
  ring

theorem listRule31_v2fractional_real : CRule.HoldsFX listRule31.heads listRule31 .real :=
  ⟨hyp2F1_supported_real, fun E hE => listRule31_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [listRule31.heads]) hE)⟩

theorem listRule31_v2fractional_complex : CRule.HoldsFX listRule31.heads listRule31 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => listRule31_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [listRule31.heads]) hE)⟩

/-- `₂F₁` of a binomial, for an exponent that is a natural number or not an integer. -/
theorem rule44_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule44.conditions rule44.body rule44.result := by
  intro env hcs t hF
  simp [rule44, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, h0, hB⟩ := hcs
  have hr := Hyp2F1Calc.BinomRange.of H h0 h1 h2
  have hB' := H.not_nonposInt_of_or hB
  have hm : m + 1 ≠ 0 := Hyp2F1Calc.ne_zero_of_not_nonposInt hB'
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have hb : b ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨(H.range_split K A hr p2).2.1, hF1.mono fun v hv => K.defined_add_one hv⟩,
    .inl ⟨hb, hm⟩⟩, .inl h0,
    hF2.mono fun v hv => (H.range_dom K A hr hB' (by ring) hv).1⟩, ?_⟩
  have h := (H.range_binom K A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1)) (ρ := t⁻¹)
    (c := m + 2) hr hB' (by ring) p2 ((hasDerivAt_id' t).congr_deriv (by field_simp))
    ((K.hasDerivAt_scale (K.defined_add_one p1)).congr_deriv (by field_simp))).mul_const
      ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule44_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule44.heads]) hE)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule44_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule44.heads]) hE)⟩

theorem rule45_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (H : Hyp2F1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule45_nondegenerate.conditions rule45_nondegenerate.body rule45_nondegenerate.result := by
  intro env hcs t hF
  simp [rule45_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  have hn : ∀ k : ℤ, n ≠ k := by tauto
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := by
    rcases hcs.2.1 with ⟨k, hk⟩ | h
    · exact absurd hk (hm k)
    · exact h.2
  have hb : b ≠ 0 := by tauto
  have hc : c ≠ 0 := by tauto
  have hd : d ≠ 0 := by tauto
  have hB : ¬NonposInt (n + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hn (k - 1) (by push_cast; linear_combination h)
  have hn1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linear_combination h)
  have e1 : ∀ v, 1 - (1 + d * v * c⁻¹) = -(d * (c⁻¹ * b⁻¹)) * (b * v) := fun v => by
    field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have off : ∀ v, P.powDefined (b * v) m → Off (1 + d * v * c⁻¹) := fun v hv => by
    have := H.off _ _ (H.scale _ _ _ hl hv) hm
    rwa [← e1, sub_sub_cancel] at this
  obtain ⟨d1, e2⟩ := A.mul_base _ (b * t) m (Or.inr hl) (H.scale _ _ _ hl p1) p1
  have hL := A.ne_zero _ _ d1
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨.inl ⟨hb, hc⟩, d1⟩,
    .inl ⟨⟨hd, hn1⟩, hL⟩⟩, .inl hc,
    hF1.mono fun v hv => .inl ⟨by ring, hB, .inl (off v hv)⟩⟩, ?_⟩
  have h := (H.mul_left (a := -m) (b := n + 1) (c := n + 2) (p := m) (ρ := d * (c + d * t)⁻¹)
    (y := fun v => P.pow (c + d * v) (n + 1)) (z := fun v => 1 + d * v * c⁻¹) hB (by ring) (by ring)
    (off t p1) ((K.hasDerivAt_affine (K.defined_add_one p2)).congr_deriv (by field_simp))
    ((((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).const_add 1 |>.congr_deriv (by
      field_simp))).const_mul
      ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ * ((n + 1)⁻¹ * d⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [e1, e2, K.pow_add_one n u0]
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = L at *
  field_simp

theorem rule45_nondegenerate_v2fractional_real : CRule.HoldsFX rule45_nondegenerate.heads rule45_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule45_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule45_nondegenerate.heads, rule45.heads]) hE)⟩

theorem rule45_nondegenerate_v2fractional_complex : CRule.HoldsFX rule45_nondegenerate.heads rule45_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule45_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule45_nondegenerate.heads, rule45.heads]) hE)⟩

end

end OSR.Rubi.S1_1_1_2
