module

public import OSR.Rubi.C1.S1_1_1_3.Stated5
public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x)^m (c + d x)^n (e + f x)^p dx`: with `w` one of the linear terms, the other two are
`1 - z₁` and `1 - z₂` up to constant factors, where `z₁` and `z₂` are multiples of `w`. -/

namespace OSR.Rubi.S1_1_1_3

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule73_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule73_nondegenerate.conditions rule73_nondegenerate.body rule73_nondegenerate.result := by
  intro env hcs t hF
  simp [rule73_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have b0 : b ≠ 0 := by tauto
  have hc : I.lt 0 c := by tauto
  have c0 := (H.inv_pos c hc).2
  have e0 : e ≠ 0 := by tauto
  have hn := H.exponent (l := c) (p := n) (.inr hc) (.inl hcs.2.1)
  have hp := H.exponent (l := e) (p := p) (by tauto) (by tauto)
  have hB : ¬NonposInt (m + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨⟨(AppellF1Calc.factor K H A c0 hn p2).2.1, (AppellF1Calc.factor K H A e0 hp p4).2.1⟩,
    hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨b0, hm1⟩⟩, ⟨.inl c0, .inl e0⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (AppellF1Calc.factor K H A c0 hn hv.1).1,
      (AppellF1Calc.factor K H A e0 hp hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1Calc.binom K H A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1))
    (σ := t⁻¹ * P.pow (b * t) (m + 1)) c0 e0 hn hp hB p2 p4
    ((K.hasDerivAt_scale (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_id' t)
    (by field_simp)).mul_const ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem rule73_nondegenerate_v2fractional_real : CRule.HoldsFX rule73_nondegenerate.heads rule73_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => rule73_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule73_nondegenerate.heads, rule73.heads]) hE)⟩

theorem rule73_nondegenerate_v2fractional_complex : CRule.HoldsFX rule73_nondegenerate.heads rule73_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule73_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule73_nondegenerate.heads, rule73.heads]) hE)⟩

theorem listRule61_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" listRule61_nondegenerate.conditions listRule61_nondegenerate.body listRule61_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule61_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have b0 : b ≠ 0 := by tauto
  have hc : I.lt 0 c := by tauto
  have c0 := (H.inv_pos c hc).2
  have e0 : e ≠ 0 := by tauto
  have hn := H.exponent (l := c) (p := n) (.inr hc) (.inl hcs.2.1)
  have hp := H.exponent (l := e) (p := p) (by tauto) (by tauto)
  have hB : ¬NonposInt (m + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  refine ⟨⟨⟨⟨⟨(AppellF1Calc.factor K H A c0 hn p2).2.1, (AppellF1Calc.factor K H A e0 hp p4).2.1⟩,
    hF1.mono fun v hv => K.defined_add_one hv⟩, .inl ⟨b0, hm1⟩⟩, ⟨.inl c0, .inl e0⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (AppellF1Calc.factor K H A c0 hn hv.1).1,
      (AppellF1Calc.factor K H A e0 hp hv.2).1⟩⟩, ?_⟩
  have h := (AppellF1Calc.binom K H A (w := fun v => v) (y := fun v => P.pow (b * v) (m + 1))
    (σ := t⁻¹ * P.pow (b * t) (m + 1)) c0 e0 hn hp hB p2 p4
    ((K.hasDerivAt_scale (K.defined_add_one p1)).congr_deriv (by field_simp)) (hasDerivAt_id' t)
    (by field_simp)).mul_const ((m + 1)⁻¹ * b⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [K.pow_add_one m u0]
  field_simp

theorem listRule61_nondegenerate_v2fractional_real : CRule.HoldsFX listRule61_nondegenerate.heads listRule61_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => listRule61_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [listRule61_nondegenerate.heads, listRule61.heads]) hE)⟩

theorem listRule61_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule61_nondegenerate.heads listRule61_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => listRule61_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [listRule61_nondegenerate.heads, listRule61.heads]) hE)⟩

theorem rule74_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule74_nondegenerate.conditions rule74_nondegenerate.body rule74_nondegenerate.result := by
  intro env hcs t hF
  simp [rule74_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hn : ∀ k : ℤ, n ≠ k := by tauto
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have c0 : c ≠ 0 := by tauto
  have d0 : d ≠ 0 := by tauto
  have hD : d * e + -(c * f) ≠ 0 := by tauto
  have L0 : d * (d * e + -(c * f))⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero hD)
  have hm := H.exponent (p := m) (.inr hl) (.inl hcs.1)
  have hp := H.exponent (l := d * (d * e + -(c * f))⁻¹) (p := p) (by tauto) (by tauto)
  have hB : ¬NonposInt (n + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hn (k - 1) (by push_cast; linear_combination h)
  have hm1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have s1 : ∀ v, P.powDefined (b * v) m → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := 1 + d * v * c⁻¹) l0 hm hv (by field_simp; ring)
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(f * (c + d * v) * (d * e + -(c * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p1
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl ⟨b0, c0⟩, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨d0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl c0, .inl hD⟩,
    (hF1.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k1 : ∀ v, 1 + d * v * c⁻¹ = c⁻¹ * (c + d * v) := fun v => by field_simp
  have k2 : ∀ v, -(f * (c + d * v) * (d * e + -(c * f))⁻¹) =
      -(f * (d * e + -(c * f))⁻¹) * (c + d * v) := fun v => by ring
  simp only [k1, k2] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.mul_left (b₁ := -m) (b₂ := -p) (w := fun v => c + d * v)
    (y := fun v => P.pow (c + d * v) (n + 1)) (σ := d * (c + d * t)⁻¹ * P.pow (c + d * t) (n + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine (K.defined_add_one p2)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul d).const_add c) (by field_simp)).mul_const
    ((P.pow (d * (d * e + -(c * f))⁻¹) p)⁻¹ * ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ *
      ((n + 1)⁻¹ * d⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one n u0]
  generalize P.pow (d * (d * e + -(c * f))⁻¹) p = L at *
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = M at *
  field_simp

theorem rule74_nondegenerate_v2fractional_real : CRule.HoldsFX rule74_nondegenerate.heads rule74_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => rule74_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule74_nondegenerate.heads, rule74.heads]) hE)⟩

theorem rule74_nondegenerate_v2fractional_complex : CRule.HoldsFX rule74_nondegenerate.heads rule74_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule74_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule74_nondegenerate.heads, rule74.heads]) hE)⟩

theorem listRule62_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" listRule62_nondegenerate.conditions listRule62_nondegenerate.body listRule62_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule62_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hn : ∀ k : ℤ, n ≠ k := by tauto
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have c0 : c ≠ 0 := by tauto
  have d0 : d ≠ 0 := by tauto
  have hD : d * e + -(c * f) ≠ 0 := by tauto
  have L0 : d * (d * e + -(c * f))⁻¹ ≠ 0 := mul_ne_zero d0 (inv_ne_zero hD)
  have hm := H.exponent (p := m) (.inr hl) (.inl hcs.1)
  have hp := H.exponent (l := d * (d * e + -(c * f))⁻¹) (p := p) (by tauto) (by tauto)
  have hB : ¬NonposInt (n + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hn (k - 1) (by push_cast; linear_combination h)
  have hm1 : n + 1 ≠ 0 := fun h => hn (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have s1 : ∀ v, P.powDefined (b * v) m → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := 1 + d * v * c⁻¹) l0 hm hv (by field_simp; ring)
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(f * (c + d * v) * (d * e + -(c * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p1
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl ⟨b0, c0⟩, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨d0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl c0, .inl hD⟩,
    (hF1.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k1 : ∀ v, 1 + d * v * c⁻¹ = c⁻¹ * (c + d * v) := fun v => by field_simp
  have k2 : ∀ v, -(f * (c + d * v) * (d * e + -(c * f))⁻¹) =
      -(f * (d * e + -(c * f))⁻¹) * (c + d * v) := fun v => by ring
  simp only [k1, k2] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.mul_left (b₁ := -m) (b₂ := -p) (w := fun v => c + d * v)
    (y := fun v => P.pow (c + d * v) (n + 1)) (σ := d * (c + d * t)⁻¹ * P.pow (c + d * t) (n + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine (K.defined_add_one p2)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul d).const_add c) (by field_simp)).mul_const
    ((P.pow (d * (d * e + -(c * f))⁻¹) p)⁻¹ * ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ *
      ((n + 1)⁻¹ * d⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one n u0]
  generalize P.pow (d * (d * e + -(c * f))⁻¹) p = L at *
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = M at *
  field_simp

theorem listRule62_nondegenerate_v2fractional_real : CRule.HoldsFX listRule62_nondegenerate.heads listRule62_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => listRule62_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [listRule62_nondegenerate.heads, listRule62.heads]) hE)⟩

theorem listRule62_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule62_nondegenerate.heads listRule62_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => listRule62_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [listRule62_nondegenerate.heads, listRule62.heads]) hE)⟩

theorem rule76_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule76_nondegenerate.conditions rule76_nondegenerate.body rule76_nondegenerate.result := by
  intro env hcs t hF
  simp [rule76_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have hl : I.lt 0 (b * (b * c + -(a * d))⁻¹) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have hC : b * c + -(a * d) ≠ 0 := fun h => right_ne_zero_of_mul l0 (by rw [h, inv_zero])
  have hD : b * e + -(a * f) ≠ 0 := by tauto
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hp := H.exponent (l := b * (b * e + -(a * f))⁻¹) (p := p) (.inl hcs.2.2.1) (by tauto)
  have hn := H.exponent (p := n) (.inr hl) (.inl hcs.2.1)
  have hB : ¬NonposInt (m + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  obtain ⟨j, hj⟩ := hcs.2.2.1
  have q0 : P.powDefined b (p + 1) ∧ P.pow b (p + 1) = b ^ j * b := by
    have e : p + 1 = ((j + 1 : ℤ) : 𝕜) := by rw [hj]; push_cast; ring
    rw [e, K.pow_int, zpow_add_one₀ b0]
    exact ⟨K.int_defined _ _ b0, rfl⟩
  have q1 : P.pow (b * e + -(a * f)) p = (b * e + -(a * f)) ^ j := by rw [hj, K.pow_int]
  have q2 : P.pow (b * (b * e + -(a * f))⁻¹) p = b ^ j * ((b * e + -(a * f)) ^ j)⁻¹ := by
    rw [hj, K.pow_int, mul_zpow, inv_zpow]
  have b1 := zpow_ne_zero j b0
  have D1 := zpow_ne_zero j hD
  refine ⟨⟨⟨⟨hj ▸ K.int_defined _ _ hD, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨q0.1, .inl hC, d₁⟩, .inl ⟨⟨q0.2 ▸ mul_ne_zero b1 b0, hm1⟩, n₁⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  rw [q0.2, q1]
  rw [q2] at e₂ n₂
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((b * e + -(a * f)) ^ j * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * (b ^ j * b)⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize (b * e + -(a * f)) ^ j = E at *
  generalize b ^ j = B at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rule76_nondegenerate_v2fractional_real : CRule.HoldsFX rule76_nondegenerate.heads rule76_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => rule76_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule76_nondegenerate.heads, rule76.heads]) hE)⟩

theorem rule76_nondegenerate_v2fractional_complex : CRule.HoldsFX rule76_nondegenerate.heads rule76_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule76_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule76_nondegenerate.heads, rule76.heads]) hE)⟩

theorem listRule64_nondegenerate_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" listRule64_nondegenerate.conditions listRule64_nondegenerate.body listRule64_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule64_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have hl : I.lt 0 (b * (b * c + -(a * d))⁻¹) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have hC : b * c + -(a * d) ≠ 0 := fun h => right_ne_zero_of_mul l0 (by rw [h, inv_zero])
  have hD : b * e + -(a * f) ≠ 0 := by tauto
  have L0 : b * (b * e + -(a * f))⁻¹ ≠ 0 := mul_ne_zero b0 (inv_ne_zero hD)
  have hp := H.exponent (l := b * (b * e + -(a * f))⁻¹) (p := p) (.inl hcs.2.2.1) (by tauto)
  have hn := H.exponent (p := n) (.inr hl) (.inl hcs.2.1)
  have hB : ¬NonposInt (m + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  obtain ⟨j, hj⟩ := hcs.2.2.1
  have q0 : P.powDefined b (p + 1) ∧ P.pow b (p + 1) = b ^ j * b := by
    have e : p + 1 = ((j + 1 : ℤ) : 𝕜) := by rw [hj]; push_cast; ring
    rw [e, K.pow_int, zpow_add_one₀ b0]
    exact ⟨K.int_defined _ _ b0, rfl⟩
  have q1 : P.pow (b * e + -(a * f)) p = (b * e + -(a * f)) ^ j := by rw [hj, K.pow_int]
  have q2 : P.pow (b * (b * e + -(a * f))⁻¹) p = b ^ j * ((b * e + -(a * f)) ^ j)⁻¹ := by
    rw [hj, K.pow_int, mul_zpow, inv_zpow]
  have b1 := zpow_ne_zero j b0
  have D1 := zpow_ne_zero j hD
  refine ⟨⟨⟨⟨hj ▸ K.int_defined _ _ hD, hF1.mono fun v hv => K.defined_add_one hv⟩,
    ⟨q0.1, .inl hC, d₁⟩, .inl ⟨⟨q0.2 ▸ mul_ne_zero b1 b0, hm1⟩, n₁⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  rw [q0.2, q1]
  rw [q2] at e₂ n₂
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((b * e + -(a * f)) ^ j * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * (b ^ j * b)⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize (b * e + -(a * f)) ^ j = E at *
  generalize b ^ j = B at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem listRule64_nondegenerate_v2fractional_real : CRule.HoldsFX listRule64_nondegenerate.heads listRule64_nondegenerate .real :=
  ⟨appellF1_supported_real, fun E hE => listRule64_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [listRule64_nondegenerate.heads, listRule64.heads]) hE)⟩

theorem listRule64_nondegenerate_v2fractional_complex : CRule.HoldsFX listRule64_nondegenerate.heads listRule64_nondegenerate .complex :=
  ⟨appellF1_supported_complex, fun E hE => listRule64_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [listRule64_nondegenerate.heads, listRule64.heads]) hE)⟩

theorem rule78_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" rule78.conditions rule78.body rule78.result := by
  intro env hcs t hF
  simp [rule78, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have hl : I.lt 0 (b * (b * c + -(a * d))⁻¹) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have hC : b * c + -(a * d) ≠ 0 := fun h => right_ne_zero_of_mul l0 (by rw [h, inv_zero])
  have hL : I.lt 0 (b * (b * e + -(a * f))⁻¹) := by tauto
  have L0 := (H.inv_pos _ hL).2
  have hD : b * e + -(a * f) ≠ 0 := fun h => right_ne_zero_of_mul L0 (by rw [h, inv_zero])
  have hp := H.exponent (p := p) (.inr hL) (.inl hcs.2.2.1)
  have hn := H.exponent (p := n) (.inr hl) (.inl hcs.2.1)
  have hB : ¬NonposInt (m + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl hC, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨b0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((P.pow (b * (b * e + -(a * f))⁻¹) p)⁻¹ * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * b⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize P.pow (b * (b * e + -(a * f))⁻¹) p = L at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem rule78_v2fractional_real : CRule.HoldsFX rule78.heads rule78 .real :=
  ⟨appellF1_supported_real, fun E hE => rule78_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [rule78.heads]) hE)⟩

theorem rule78_v2fractional_complex : CRule.HoldsFX rule78.heads rule78 .complex :=
  ⟨appellF1_supported_complex, fun E hE => rule78_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [rule78.heads]) hE)⟩

theorem listRule66_holdsF (K : PowerCalc I P) (A : PowerAlg I P)
    (H : AppellF1Calc I P F Off) :
    AntiderivHoldsUnderF I P "x" listRule66.conditions listRule66.body listRule66.result := by
  intro env hcs t hF
  simp [listRule66, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  have hm : ∀ k : ℤ, m ≠ k := by tauto
  have hl : I.lt 0 (b * (b * c + -(a * d))⁻¹) := by tauto
  have l0 := (H.inv_pos _ hl).2
  have b0 : b ≠ 0 := by tauto
  have hC : b * c + -(a * d) ≠ 0 := fun h => right_ne_zero_of_mul l0 (by rw [h, inv_zero])
  have hL : I.lt 0 (b * (b * e + -(a * f))⁻¹) := by tauto
  have L0 := (H.inv_pos _ hL).2
  have hD : b * e + -(a * f) ≠ 0 := fun h => right_ne_zero_of_mul L0 (by rw [h, inv_zero])
  have hp := H.exponent (p := p) (.inr hL) (.inl hcs.2.2.1)
  have hn := H.exponent (p := n) (.inr hl) (.inl hcs.2.1)
  have hB : ¬NonposInt (m + 1) :=
    Hyp2F1Calc.not_nonposInt_of fun k h => hm (k - 1) (by push_cast; linear_combination h)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  obtain ⟨⟨hF1, hF2⟩, hF4⟩ := hF
  have p2 := hF2.self_of_nhds
  have p4 := hF4.self_of_nhds
  have p1 := hF1.self_of_nhds
  have u0 := K.ne_zero _ _ p1
  have s1 : ∀ v, P.powDefined (c + d * v) n → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(d * (a + b * v) * (b * c + -(a * d))⁻¹)) l0 hn hv (by
      linear_combination -(mul_inv_cancel₀ hC))
  have s2 : ∀ v, P.powDefined (e + f * v) p → _ := fun v hv =>
    AppellF1Calc.scaled K H A (z := -(f * (a + b * v) * (b * e + -(a * f))⁻¹)) L0 hp hv (by
      linear_combination -(mul_inv_cancel₀ hD))
  obtain ⟨o₁, d₁, n₁, e₁⟩ := s1 t p2
  obtain ⟨o₂, d₂, n₂, e₂⟩ := s2 t p4
  refine ⟨⟨⟨hF1.mono fun v hv => K.defined_add_one hv, ⟨⟨.inl hC, d₁⟩, .inl hD, d₂⟩,
    .inl ⟨⟨⟨b0, hm1⟩, n₁⟩, n₂⟩⟩, ⟨.inl hC, .inl hD⟩,
    (hF2.and hF4).mono fun v hv => ⟨by ring, hB, (s1 v hv.1).1, (s2 v hv.2).1⟩⟩, ?_⟩
  have k : ∀ d D v : 𝕜, -(d * (a + b * v) * D⁻¹) = -(d * D⁻¹) * (a + b * v) := fun d D v => by ring
  simp only [k] at o₁ o₂ e₁ e₂ ⊢
  have h := (H.mul_left (b₁ := -n) (b₂ := -p) (w := fun v => a + b * v)
    (y := fun v => P.pow (a + b * v) (m + 1)) (σ := b * (a + b * t)⁻¹ * P.pow (a + b * t) (m + 1))
    hB o₁ o₂ ((K.hasDerivAt_affine (K.defined_add_one p1)).congr_deriv (by field_simp))
    (((hasDerivAt_id' t).const_mul b).const_add a) (by field_simp)).mul_const
    ((P.pow (b * (b * e + -(a * f))⁻¹) p)⁻¹ * ((P.pow (b * (b * c + -(a * d))⁻¹) n)⁻¹ *
      ((m + 1)⁻¹ * b⁻¹)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [neg_neg, neg_neg, e₁, e₂, K.pow_add_one m u0]
  generalize P.pow (b * (b * e + -(a * f))⁻¹) p = L at *
  generalize P.pow (b * (b * c + -(a * d))⁻¹) n = M at *
  field_simp

theorem listRule66_v2fractional_real : CRule.HoldsFX listRule66.heads listRule66 .real :=
  ⟨appellF1_supported_real, fun E hE => listRule66_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (AppellF1Calc.real (by simp [listRule66.heads]) hE)⟩

theorem listRule66_v2fractional_complex : CRule.HoldsFX listRule66.heads listRule66 .complex :=
  ⟨appellF1_supported_complex, fun E hE => listRule66_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
    (AppellF1Calc.complex (by simp [listRule66.heads]) hE)⟩

end

end OSR.Rubi.S1_1_1_3
