module

public import OSR.Rubi.C6.S6_7_7.Stated4
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LocallyConstantBases

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: `F^(c (a + b x)) sech(d + e x)^n` for integer `n`, over ℝ and off the cut of `₂F₁` over ℂ -/

namespace OSR.Rubi.S6_7_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rule21_holdsF [CharZero 𝕜] (K : PowerCalc I P) (A : PowerAlg I P)
    (H : Hyp2F1Calc I P F Off) (C : FunCalc I) (pos : ∀ B : 𝕜, I.lt 0 B → ¬NonposInt B)
    (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    ∀ env : String → 𝕜, (∀ c ∈ rule21.conditions, CondF I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule21.body) →
      (∀ᶠ v in 𝓝 t, Off (-I.exp (2 * (env "d" + env "e" * v)))) →
      (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule21.result) ∧
        HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule21.result)
          (evalF I P (Function.update env "x" t) rule21.body) t := by
  intro env hcs t hF off
  simp [rule21, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨j, rfl⟩, he, hB⟩ := hcs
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
    off.mono fun v hv => .inl ⟨by ring, hB', .inl hv⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have d1 := (C.exp (j * (d + e * t))).comp t (hl.const_mul (j : 𝕜))
  have d2 := (C.exp (2 * (d + e * t))).comp t (hl.const_mul (2 : 𝕜))
  have d3 := (A.const_base Fb (c * (a + b * t)) lF).comp t
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have h := (H.mul_left (a := j) (p := -j) (ρ := 2 * e)
    (c := 1 + j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹))
    (y := fun v => I.exp (j * (d + e * v)) * P.pow Fb (c * (a + b * v)))
    (z := fun v => -I.exp (2 * (d + e * v))) hB' (by ring) rfl off.self_of_nhds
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

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨hyp2F1_supported_real, fun E hE env hc t hF => rule21_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (Hyp2F1Calc.real (by simp [rule21.heads]) hE) (FunCalc.realWith E)
    (fun B hB => not_nonposInt.2 fun k hk => by
      have h1 : 0 < B := hB
      have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)
    (fun k u => show Real.exp (k * u) = Real.exp u ^ k by
      rw [mul_comm, Real.exp_mul, Real.rpow_intCast]) env hc t hF
    (.of_forall fun _ => (neg_lt_zero.2 (Real.exp_pos _)).trans one_pos)⟩

theorem rule21_cut (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
    rule21.conditions rule21.body rule21.offCutComplex := by
  refine cutThin_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rule21] at hc'
  simp only [rule21, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rule21], (varies_exp t (1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.1)).congr fun v => by
        slope_values [rule21]
        rw [one_mul]; exact congrArg (fun y => 1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of `₂F₁`, over ℂ. -/
theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  holdsFX_offCut_plain rfl rfl (by simp [rule21]) (by simp [Supported, rule21.heads, Heads.hypergeometric2F1])
    (fun E _ => rule21_cut E) fun E hE env hc t hF hS =>
    rule21_holdsF (PowerCalc.complexWith E) (PowerAlg.complexWith E)
      (Hyp2F1Calc.complex (by simp [rule21.heads]) hE) (FunCalc.complexWith E)
      (fun B hB => not_nonposInt.2 fun k hk => by
        have h1 : 0 < B.re := hB.2.2
        have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
        have h3 := congrArg Complex.re hk
        simp at h3
        linarith)
      (fun k u => Complex.exp_int_mul u k) env hc t hF
      (hS.mono fun v hv => by
        have := hv _ (List.mem_singleton.2 rfl)
        simpa [rule21, evalF, sub_neg_eq_add] using this)

end

end OSR.Rubi.S6_7_7
