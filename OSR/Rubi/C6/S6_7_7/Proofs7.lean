module

public import OSR.Rubi.C6.S6_7_7.Stated4
public import OSR.Toolkit.Hypergeometric2F1Exp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md)

`∫ F^(c (a + b x)) csch(d + e x)^n dx` for an integer `n < 0`: `₂F₁` is a polynomial in
`e^(2 (d + e x))`. -/

namespace OSR.Rubi.S6_7_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule22_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I)
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivHoldsUnderF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body
        rule22_nondegenerate.result := by
  intro env hcs' t hF
  simp [rule22_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬NonposInt (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) :=
    hB.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) * (2 * (e)) := by
    field_simp
  have hD : e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 he)
  have hw : HasDerivAt (fun v => (d + e * v)) (e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d))
  have h := (H.exp_deriv A C hj (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) hκ (by ring) hw lF e1).const_mul
      (P.pow (-2 : 𝕜) j * (e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 h20), by assumption⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .of_forall fun v => Hyp2F1Calc.exp_dom hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne ((d + e * t))
    have e3 : I.exp (2 * ((d + e * t))) = I.exp ((d + e * t)) ^ 2 := by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csch_eq, C.sinh_exp, e3, ex, ← e1]
    rw [sub_eq_add_neg (I.exp _), inv_sinh_zpow E0, one_mul]
    field_simp
  · dsimp only
    
    ring_nf

/-- RUBI 6.7.7 #20 for `n < 0` and `n/2 + b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℝ. -/
theorem rule22_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule22_nondegenerate.heads rule22_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule22_nondegenerate_holdsF (PowerCalc.realWith E)
      (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule22_nondegenerate.heads, rule22.heads]) hE) (FunCalc.realWith E)
    (fun k h => Int.cast_lt_zero.1 h) (fun k u => show Real.exp (k * u) = Real.exp u ^ k by
      rw [mul_comm, Real.exp_mul, Real.rpow_intCast])⟩

/-- RUBI 6.7.7 #20 for `n < 0` and `n/2 + b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rule22_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule22_nondegenerate.heads rule22_nondegenerate .complex :=
  ⟨hyp2F1_supported_complex, fun E hE => rule22_nondegenerate_holdsF (PowerCalc.complexWith E)
    (PowerAlg.complexWith E) (Hyp2F1Calc.complex (by simp [rule22_nondegenerate.heads,
        rule22.heads]) hE)
    (FunCalc.complexWith E) (fun k h => by simpa using h.2)
    (fun k u => Complex.exp_int_mul u k)⟩

end

end OSR.Rubi.S6_7_7
