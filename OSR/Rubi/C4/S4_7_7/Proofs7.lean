module

public import OSR.Rubi.C4.S4_7_7.Stated4
public import OSR.Toolkit.Hypergeometric2F1Exp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md)

`∫ F^(c (a + b x)) sec(d + e x)^n dx` and its `csc` form for an integer `n < 0`, over ℂ: `₂F₁` is a
polynomial in `e^(2 i (d + e x))`. -/

namespace OSR.Rubi.S4_7_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule21_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.cos u = (I.exp (ι * u) + (I.exp (ι * u))⁻¹) * 2⁻¹)
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivHoldsUnderF I P "x" rule21_nondegenerate.conditions rule21_nondegenerate.body
        rule21_nondegenerate.result := by
  intro env hcs' t hF
  simp [rule21_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n, env "k" = k at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have ι0 : ι ≠ 0 := fun h => by rw [h] at hι; simp at hι
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬NonposInt (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) :=
    hB.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : ι * e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) * (2 * (ι * e)) := by
    field_simp
    linear_combination b * c * I.ln Fb * hι
  have hD : ι * e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 (mul_ne_zero ι0 he))
  have hw : HasDerivAt (fun v => ι * (d + k * I.pi + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d + k * I.pi)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + k * I.pi + e * v))) = I.exp (ι * k * j * I.pi) * I.exp (ι * j
      * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + k * I.pi + e * v)) = ι * k * j * I.pi + ι * j * (d + e * v) by ring,
        C.exp_add]
  have s2 : ∀ v, I.exp (2 * (ι * (d + k * I.pi + e * v))) = I.exp (2 * ι * k * I.pi) * I.exp (2 * ι
      * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + k * I.pi + e * v)) = 2 * ι * k * I.pi + 2 * ι * (d + e * v) by ring,
        C.exp_add]
  have h := (H.exp_deriv A C hj (σ := -1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (2 : 𝕜) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ h20, by assumption⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .of_forall fun v => Hyp2F1Calc.exp_dom hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + k * I.pi + e * t))
    have e3 : I.exp (2 * (ι * (d + k * I.pi + e * t))) = I.exp (ι * (d + k * I.pi + e * t)) ^ 2 :=
        by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.sec_eq, hcs, e3, ex, ← e1]
    rw [inv_cosh_zpow E0, neg_one_mul, sub_neg_eq_add]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #19 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rule21_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule21_nondegenerate.heads rule21_nondegenerate .complex :=
  ⟨by simp [Supported, rule21_nondegenerate.heads, rule21.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rule21_nondegenerate.heads, rule21.heads]) _ rfl
    simp only [Ext.Gives, Heads.imaginaryUnit] at h1
    exact rule21_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (Hyp2F1Calc.complex (by simp [rule21_nondegenerate.heads, rule21.heads]) hE)
          (FunCalc.complexWith E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.cos u = _ from by
        change Complex.cos u = (Complex.exp (Complex.I * u) + (Complex.exp (Complex.I * u))⁻¹) * 2⁻¹
        rw [Complex.cos, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

theorem rule22_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.cos u = (I.exp (ι * u) + (I.exp (ι * u))⁻¹) * 2⁻¹)
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivHoldsUnderF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body
        rule22_nondegenerate.result := by
  intro env hcs' t hF
  simp [rule22_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have ι0 : ι ≠ 0 := fun h => by rw [h] at hι; simp at hι
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬NonposInt (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) :=
    hB.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : ι * e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) * (2 * (ι * e)) := by
    field_simp
    linear_combination b * c * I.ln Fb * hι
  have hD : ι * e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 (mul_ne_zero ι0 he))
  have hw : HasDerivAt (fun v => ι * (d + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + e * v))) = I.exp (ι * j * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + e * v)) = ι * j * (d + e * v) by ring]
  have s2 : ∀ v, I.exp (2 * (ι * (d + e * v))) = I.exp (2 * ι * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + e * v)) = 2 * ι * (d + e * v) by ring]
  have h := (H.exp_deriv A C hj (σ := -1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (2 : 𝕜) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ h20, by assumption⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .of_forall fun v => Hyp2F1Calc.exp_dom hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + e * t))
    have e3 : I.exp (2 * (ι * (d + e * t))) = I.exp (ι * (d + e * t)) ^ 2 := by rw [two_mul,
        C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.sec_eq, hcs, e3, ex, ← e1]
    rw [inv_cosh_zpow E0, neg_one_mul, sub_neg_eq_add]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #20 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rule22_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule22_nondegenerate.heads rule22_nondegenerate .complex :=
  ⟨by simp [Supported, rule22_nondegenerate.heads, rule22.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rule22_nondegenerate.heads, rule22.heads]) _ rfl
    simp only [Ext.Gives, Heads.imaginaryUnit] at h1
    exact rule22_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (Hyp2F1Calc.complex (by simp [rule22_nondegenerate.heads, rule22.heads]) hE)
          (FunCalc.complexWith E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.cos u = _ from by
        change Complex.cos u = (Complex.exp (Complex.I * u) + (Complex.exp (Complex.I * u))⁻¹) * 2⁻¹
        rw [Complex.cos, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

theorem rule23_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.sin u = -ι * ((I.exp (ι * u) - (I.exp (ι * u))⁻¹) * 2⁻¹))
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivHoldsUnderF I P "x" rule23_nondegenerate.conditions rule23_nondegenerate.body
        rule23_nondegenerate.result := by
  intro env hcs' t hF
  simp [rule23_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n, env "k" = k at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have ι0 : ι ≠ 0 := fun h => by rw [h] at hι; simp at hι
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬NonposInt (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) :=
    hB.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : ι * e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) * (2 * (ι * e)) := by
    field_simp
    linear_combination b * c * I.ln Fb * hι
  have hD : ι * e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 (mul_ne_zero ι0 he))
  have hw : HasDerivAt (fun v => ι * (d + k * I.pi + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d + k * I.pi)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + k * I.pi + e * v))) = I.exp (ι * k * j * I.pi) * I.exp (ι * j
      * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + k * I.pi + e * v)) = ι * k * j * I.pi + ι * j * (d + e * v) by ring,
        C.exp_add]
  have s2 : ∀ v, I.exp (2 * (ι * (d + k * I.pi + e * v))) = I.exp (2 * ι * k * I.pi) * I.exp (2 * ι
      * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + k * I.pi + e * v)) = 2 * ι * k * I.pi + 2 * ι * (d + e * v) by ring,
        C.exp_add]
  have h := (H.exp_deriv A C hj (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (-(2 * ι)) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero h20 ι0)), by assumption⟩, lF, .inl hD⟩,
        ⟨lF, .inl he⟩,
      .of_forall fun v => Hyp2F1Calc.exp_dom hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + k * I.pi + e * t))
    have e3 : I.exp (2 * (ι * (d + k * I.pi + e * t))) = I.exp (ι * (d + k * I.pi + e * t)) ^ 2 :=
        by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csc_eq, hcs, e3, ex, ← e1]
    rw [mul_inv, mul_zpow, sub_eq_add_neg (I.exp _), inv_sinh_zpow E0, one_mul,
      show (-ι)⁻¹ = ι by field_simp; linear_combination -hι,
      show -(2 * ι) = ι * -2 by ring, mul_zpow]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #21 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rule23_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule23_nondegenerate.heads rule23_nondegenerate .complex :=
  ⟨by simp [Supported, rule23_nondegenerate.heads, rule23.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rule23_nondegenerate.heads, rule23.heads]) _ rfl
    simp only [Ext.Gives, Heads.imaginaryUnit] at h1
    exact rule23_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (Hyp2F1Calc.complex (by simp [rule23_nondegenerate.heads, rule23.heads]) hE)
          (FunCalc.complexWith E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.sin u = _ from by
        change Complex.sin u = -Complex.I * ((Complex.exp (Complex.I * u) - (Complex.exp (Complex.I
            * u))⁻¹) * 2⁻¹)
        rw [Complex.sin, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

theorem rule24_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.sin u = -ι * ((I.exp (ι * u) - (I.exp (ι * u))⁻¹) * 2⁻¹))
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivHoldsUnderF I P "x" rule24_nondegenerate.conditions rule24_nondegenerate.body
        rule24_nondegenerate.result := by
  intro env hcs' t hF
  simp [rule24_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have ι0 : ι ≠ 0 := fun h => by rw [h] at hι; simp at hι
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬NonposInt (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) :=
    hB.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : ι * e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) * (2 * (ι * e)) := by
    field_simp
    linear_combination b * c * I.ln Fb * hι
  have hD : ι * e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 (mul_ne_zero ι0 he))
  have hw : HasDerivAt (fun v => ι * (d + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + e * v))) = I.exp (ι * j * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + e * v)) = ι * j * (d + e * v) by ring]
  have s2 : ∀ v, I.exp (2 * (ι * (d + e * v))) = I.exp (2 * ι * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + e * v)) = 2 * ι * (d + e * v) by ring]
  have h := (H.exp_deriv A C hj (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (-(2 * ι)) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero h20 ι0)), by assumption⟩, lF, .inl hD⟩,
        ⟨lF, .inl he⟩,
      .of_forall fun v => Hyp2F1Calc.exp_dom hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + e * t))
    have e3 : I.exp (2 * (ι * (d + e * t))) = I.exp (ι * (d + e * t)) ^ 2 := by rw [two_mul,
        C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csc_eq, hcs, e3, ex, ← e1]
    rw [mul_inv, mul_zpow, sub_eq_add_neg (I.exp _), inv_sinh_zpow E0, one_mul,
      show (-ι)⁻¹ = ι by field_simp; linear_combination -hι,
      show -(2 * ι) = ι * -2 by ring, mul_zpow]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #22 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rule24_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule24_nondegenerate.heads rule24_nondegenerate .complex :=
  ⟨by simp [Supported, rule24_nondegenerate.heads, rule24.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rule24_nondegenerate.heads, rule24.heads]) _ rfl
    simp only [Ext.Gives, Heads.imaginaryUnit] at h1
    exact rule24_nondegenerate_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (Hyp2F1Calc.complex (by simp [rule24_nondegenerate.heads, rule24.heads]) hE)
          (FunCalc.complexWith E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.sin u = _ from by
        change Complex.sin u = -Complex.I * ((Complex.exp (Complex.I * u) - (Complex.exp (Complex.I
            * u))⁻¹) * 2⁻¹)
        rw [Complex.sin, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

end

end OSR.Rubi.S4_7_7
