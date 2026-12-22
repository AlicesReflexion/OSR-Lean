module

public import OSR.Rubi.C1.S1_1_1_2.Stated3
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x)^m (c + d x)^n dx` for an integer `n`: `z = -d (a + b x)/(b c - a d)` is off the cut for
`d/(b c - a d) > 0`, and `₂F₁` is a polynomial in `z` for `n > 0`. -/

namespace OSR.Rubi.S1_1_1_2

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem listRule30_nondegenerate_holdsF (K : PowerCalc I P) (H : Hyp2F1Calc I P F Off) (hO : ∀ u,
    Off (1 - u) → Off (-u))
    (hp : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 < k) :
    AntiderivHoldsUnderF I P "x" listRule30_nondegenerate.conditions listRule30_nondegenerate.body
        listRule30_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule30_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hb0 : b ≠ 0 := by assumption
  have hA : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * v) m := by assumption
  have hC : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hl : I.lt 0 (k : 𝕜) ∨ I.lt 0 (d * (b * c + -(a * d))⁻¹) :=
    (by assumption : I.lt 0 (k : 𝕜) ∨ (¬b * c + -(a * d) = 0 ∨ P.powDefined (b * c + -(a * d)) (-1))
        ∧
      I.lt 0 (d * (b * c + -(a * d))⁻¹)).imp_right And.right
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have hb := Hyp2F1Calc.not_nonposInt_of (p := m + 1)
    fun k h => hm (k - 1) (by push_cast; linear_combination h)
  generalize eD : b * c + -(a * d) = D at *
  have ho : ∀ v, P.powDefined (a + b * v) m → Off (-(d * (a + b * v) * D⁻¹)) ∨
      NonposInt (-(k : 𝕜)) := fun v hv => by
    rcases hl with h | h
    · refine Or.inr ⟨k.toNat, ?_⟩
      have h1 := Int.toNat_of_nonneg (hp k h).le
      rw [show ((k.toNat : ℕ) : 𝕜) = ((k.toNat : ℤ) : 𝕜) by push_cast; rfl, h1]
    · have h1 := hO _ (H.off _ _ (H.scale _ _ _ h hv) hm)
      rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
      exact Or.inl h1
  have p1 := hA.self_of_nhds
  have hA0 := K.ne_zero _ _ p1
  have d1 : P.powDefined D k := K.int_defined _ _ hD
  have d2 : P.powDefined b (k + 1) := by exact_mod_cast K.int_defined _ (k + 1) hb0
  have e1 : P.pow b (k + 1) = b ^ k * b := by rw [K.pow_add_one _ hb0, K.pow_int]
  have d3 : P.pow b (k + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hb0) hb0
  have hy := K.hasDerivAt_comp' (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => -(d * (a + b * v) * D⁻¹)) (-(d * b * D⁻¹)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul d |>.mul_const
        D⁻¹).fun_neg
  obtain ⟨F', h1, h2⟩ := H.deriv (-(k : 𝕜)) (m + 1) _ hb (ho t p1)
  have e2 : 1 - -(d * (a + b * t) * D⁻¹) = b * (c + d * t) * D⁻¹ := by
    field_simp
    rw [← eD]; ring
  rw [e2, neg_neg, K.pow_int] at h2
  have hs : ∀ v, F (-(k : 𝕜)) (m + 1) (m + 2) v = F (-(k : 𝕜)) (m + 1) (m + 1 + 1) v := fun v => by
    rw [show m + 2 = m + 1 + 1 by ring]
  have hdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain Off (-(k : 𝕜)) (m + 1) (m + 2)
      (-(d * (a + b * v) * D⁻¹)) := hA.mono fun v hv => Or.inl ⟨by ring, hb, ho v hv⟩
  refine ⟨by
    refine ⟨⟨⟨d1, hA.mono fun v hv => K.defined_add_one hv⟩, ?_⟩, ?_, hdom⟩ <;> simp_all, ?_⟩
  simp only [hs, e1]
  refine (((hy.const_mul _).mul_const _).fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ hA0, K.pow_int]
  simp only [mul_zpow, inv_zpow] at h2
  have z1 := zpow_ne_zero k hb0
  have z2 := zpow_ne_zero k hD
  generalize P.pow (a + b * t) m = X
  generalize F (-(k : 𝕜)) (m + 1) (m + 1 + 1) (-(d * (a + b * t) * D⁻¹)) = W at *
  generalize b ^ k = B₁, D ^ k = D₁, (c + d * t) ^ k = C₁ at *
  have h5 : X * D₁ * B₁⁻¹ * (m + 1)⁻¹ * ((m + 1) * (B₁ * C₁ * D₁⁻¹)) = X * C₁ := by field_simp
  rw [← h5, ← h2]
  field_simp
  ring

/-- RUBI 1.1.1.2 #30 for `n > 0` or `d/(b c - a d) > 0`, over ℝ. -/
theorem listRule30_nondegenerate_v2fractional_real :
    CRule.HoldsFX listRule30_nondegenerate.heads listRule30_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => listRule30_nondegenerate_holdsF (PowerCalc.realWith E)
    (Hyp2F1Calc.real (by simp [listRule30_nondegenerate.heads, listRule30.heads]) hE)
    (fun u h => by linarith) fun k h => Int.cast_pos.1 h⟩

/-- RUBI 1.1.1.2 #30 for `n > 0` or `d/(b c - a d) > 0`, over ℂ. -/
theorem listRule30_nondegenerate_v2fractional_complex :
    CRule.HoldsFX listRule30_nondegenerate.heads listRule30_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => listRule30_nondegenerate_holdsF (PowerCalc.complexWith E)
    (Hyp2F1Calc.complex (by simp [listRule30_nondegenerate.heads, listRule30.heads]) hE)
    (fun u h => by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [sub_sub_cancel, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add] at h ⊢
      exact h.imp (fun h => by linarith) id) fun k h => by
      obtain ⟨-, h2⟩ := h
      simpa using h2⟩

theorem rule48_nondegenerate_holdsF (K : PowerCalc I P) (H : Hyp2F1Calc I P F Off) (hO : ∀ u, Off (1
    - u) → Off (-u))
    (hp : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 < k) :
    AntiderivHoldsUnderF I P "x" rule48_nondegenerate.conditions rule48_nondegenerate.body
        rule48_nondegenerate.result := by
  intro env hcs t hF
  simp [rule48_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hb0 : b ≠ 0 := by assumption
  have hA : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * v) m := by assumption
  have hC : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hl : I.lt 0 (k : 𝕜) ∨ I.lt 0 (d * (b * c + -(a * d))⁻¹) :=
    (by assumption : I.lt 0 (k : 𝕜) ∨ (¬b * c + -(a * d) = 0 ∨ P.powDefined (b * c + -(a * d)) (-1))
        ∧
      I.lt 0 (d * (b * c + -(a * d))⁻¹)).imp_right And.right
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have hb := Hyp2F1Calc.not_nonposInt_of (p := m + 1)
    fun k h => hm (k - 1) (by push_cast; linear_combination h)
  generalize eD : b * c + -(a * d) = D at *
  have ho : ∀ v, P.powDefined (a + b * v) m → Off (-(d * (a + b * v) * D⁻¹)) ∨
      NonposInt (-(k : 𝕜)) := fun v hv => by
    rcases hl with h | h
    · refine Or.inr ⟨k.toNat, ?_⟩
      have h1 := Int.toNat_of_nonneg (hp k h).le
      rw [show ((k.toNat : ℕ) : 𝕜) = ((k.toNat : ℤ) : 𝕜) by push_cast; rfl, h1]
    · have h1 := hO _ (H.off _ _ (H.scale _ _ _ h hv) hm)
      rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
      exact Or.inl h1
  have p1 := hA.self_of_nhds
  have hA0 := K.ne_zero _ _ p1
  have d1 : P.powDefined D k := K.int_defined _ _ hD
  have d2 : P.powDefined b (k + 1) := by exact_mod_cast K.int_defined _ (k + 1) hb0
  have e1 : P.pow b (k + 1) = b ^ k * b := by rw [K.pow_add_one _ hb0, K.pow_int]
  have d3 : P.pow b (k + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hb0) hb0
  have hy := K.hasDerivAt_comp' (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => -(d * (a + b * v) * D⁻¹)) (-(d * b * D⁻¹)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul d |>.mul_const
        D⁻¹).fun_neg
  obtain ⟨F', h1, h2⟩ := H.deriv (-(k : 𝕜)) (m + 1) _ hb (ho t p1)
  have e2 : 1 - -(d * (a + b * t) * D⁻¹) = b * (c + d * t) * D⁻¹ := by
    field_simp
    rw [← eD]; ring
  rw [e2, neg_neg, K.pow_int] at h2
  have hs : ∀ v, F (-(k : 𝕜)) (m + 1) (m + 2) v = F (-(k : 𝕜)) (m + 1) (m + 1 + 1) v := fun v => by
    rw [show m + 2 = m + 1 + 1 by ring]
  have hdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain Off (-(k : 𝕜)) (m + 1) (m + 2)
      (-(d * (a + b * v) * D⁻¹)) := hA.mono fun v hv => Or.inl ⟨by ring, hb, ho v hv⟩
  refine ⟨by
    refine ⟨⟨⟨d1, hA.mono fun v hv => K.defined_add_one hv⟩, ?_⟩, ?_, hdom⟩ <;> simp_all, ?_⟩
  simp only [hs, e1]
  refine (((hy.const_mul _).mul_const _).fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ hA0, K.pow_int]
  simp only [mul_zpow, inv_zpow] at h2
  have z1 := zpow_ne_zero k hb0
  have z2 := zpow_ne_zero k hD
  generalize P.pow (a + b * t) m = X
  generalize F (-(k : 𝕜)) (m + 1) (m + 1 + 1) (-(d * (a + b * t) * D⁻¹)) = W at *
  generalize b ^ k = B₁, D ^ k = D₁, (c + d * t) ^ k = C₁ at *
  have h5 : X * D₁ * B₁⁻¹ * (m + 1)⁻¹ * ((m + 1) * (B₁ * C₁ * D₁⁻¹)) = X * C₁ := by field_simp
  rw [← h5, ← h2]
  field_simp
  ring

/-- RUBI release 1.1.1.2 #48 for `b c - a d ≠ 0`, and `n > 0` or `d/(b c - a d) > 0`, over ℝ. -/
theorem rule48_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule48_nondegenerate.heads rule48_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule48_nondegenerate_holdsF (PowerCalc.realWith E)
    (Hyp2F1Calc.real (by simp [rule48_nondegenerate.heads, rule48.heads]) hE)
    (fun u h => by linarith) fun k h => Int.cast_pos.1 h⟩

/-- RUBI release 1.1.1.2 #48 for `b c - a d ≠ 0`, and `n > 0` or `d/(b c - a d) > 0`, over ℂ. -/
theorem rule48_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule48_nondegenerate.heads rule48_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule48_nondegenerate_holdsF (PowerCalc.complexWith E)
    (Hyp2F1Calc.complex (by simp [rule48_nondegenerate.heads, rule48.heads]) hE)
    (fun u h => by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [sub_sub_cancel, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add] at h ⊢
      exact h.imp (fun h => by linarith) id) fun k h => by
      obtain ⟨-, h2⟩ := h
      simpa using h2⟩

end

end OSR.Rubi.S1_1_1_2
