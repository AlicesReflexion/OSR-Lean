module

public import OSR.Rubi.C6.S6_7_7.Stated4
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md)

`∫ F^(c (a + b x)) sech(d + e x)^n dx` over ℝ, `n` an integer: `z = -e^(2 (d + e x))` is negative and
`sech u = 2 e^u/(1 - z)`.  Over ℂ `1 - z` can be on the cut of `₂F₁` where the integrand is defined. -/

namespace OSR.Rubi.S6_7_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule21_nondegenerate_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) (off : ∀ u, Off (-I.exp u))
    (pos : ∀ B : 𝕜, I.lt 0 B → ¬NonposInt B)
    (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivHoldsUnderF I P "x" rule21_nondegenerate.conditions rule21_nondegenerate.body rule21_nondegenerate.result := by
  intro env hcs t hF
  simp [rule21_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨j, rfl⟩, hc, hb, he, -, -, hB⟩ := hcs
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have lF : I.lnDefined Fb := by tauto
  have hB' : ¬NonposInt (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) :=
    hB.elim (fun h => Hyp2F1Calc.not_nonposInt_of h.2) fun h => pos _ h.2
  have e1 : e * j + b * c * I.ln Fb = (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) * (2 * e) := by
    field_simp
  have hD : e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hB' ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 he)
  obtain ⟨hF1, hF2, -⟩ := hF
  refine ⟨⟨⟨⟨K.int_defined _ _ h20, hF1⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
    .of_forall fun v => .inl ⟨by ring, hB', .inl (off _)⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have d1 := (C.exp (j * (d + e * t))).comp t (hl.const_mul (j : 𝕜))
  have d2 := (C.exp (2 * (d + e * t))).comp t (hl.const_mul (2 : 𝕜))
  have d3 := (A.const_base Fb (c * (a + b * t)) lF).comp t
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have h := (H.mul_left (a := j) (p := -j) (ρ := 2 * e)
    (c := 1 + j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹))
    (y := fun v => I.exp (j * (d + e * v)) * P.pow Fb (c * (a + b * v)))
    (z := fun v => -I.exp (2 * (d + e * v))) hB' (by ring) rfl (off _)
    ((d1.fun_mul d3).congr_deriv (by
      simp only [Function.comp]
      linear_combination I.exp (j * (d + e * t)) * P.pow Fb (c * (a + b * t)) * e1))
    (d2.fun_neg.congr_deriv (by ring))).const_mul
      (P.pow 2 j * (e * j + b * c * I.ln Fb)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e3 : I.exp (2 * (d + e * t)) = I.exp (d + e * t) ^ 2 := by rw [two_mul, C.exp_add, sq]
  have hs := C.sech_ne _ hF2.self_of_nhds
  have E0 := C.exp_ne (d + e * t)
  rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, sub_neg_eq_add, C.sech_eq, C.cosh_exp, e3, ex]
  rw [C.cosh_exp] at hs
  generalize I.exp (d + e * t) = E at *
  have e4 : (E + E⁻¹) * 2⁻¹ = (1 + E ^ 2) * (2 * E)⁻¹ := by field_simp; ring
  rw [e4] at hs ⊢
  have e5 := left_ne_zero_of_mul hs
  rw [mul_inv, inv_inv, mul_zpow, mul_zpow, inv_zpow, zpow_neg, ← e1]
  field_simp

theorem rule21_nondegenerate_v2fractional_real : CRule.HoldsFX rule21_nondegenerate.heads rule21_nondegenerate .real :=
  ⟨hyp2F1_supported_real, fun E hE => rule21_nondegenerate_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule21_nondegenerate.heads, rule21.heads]) hE) (FunCalc.realWith E)
    (fun u => (neg_lt_zero.2 (Real.exp_pos u)).trans one_pos)
    (fun B hB => not_nonposInt.2 fun k hk => by
      have h1 : 0 < B := hB
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)
    (fun k u => show Real.exp (k * u) = Real.exp u ^ k by
      rw [mul_comm, Real.exp_mul, Real.rpow_intCast])⟩

end

end OSR.Rubi.S6_7_7
