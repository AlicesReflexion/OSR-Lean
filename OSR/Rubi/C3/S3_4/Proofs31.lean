module

public import OSR.Rubi.C3.S3_4.Stated
public import OSR.Rubi.C3.S3_4.Stated5
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.LogarithmLinear
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReciprocalExponent

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: integration by parts, factors in another order, and the substitution `y = x ^ n` -/

namespace OSR.Rubi.S3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.4 #17: the same function, with its factors in another order. -/
theorem rule21_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  intro env _ t hF
  simp only [rule21, DefinedF, evalF, recEnv, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rule21_fractional_real : rule21.HoldsF .real := rule21_holdsF _ _

theorem rule21_fractional_complex : rule21.HoldsF .complex := rule21_holdsF _ _

/-- RUBI 3.4 #23: the same function, with its factors in another order. -/
theorem rule31_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  intro env _ t hF
  simp only [rule31, DefinedF, evalF, recEnv, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hF ⊢
  exact ⟨hF.mono fun _ h => ⟨h.2, h.1⟩, fun Φ hΦ => ⟨.of_forall fun _ => trivial, hΦ.congr_deriv (by ring)⟩⟩

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_holdsF _ _

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_holdsF _ _

/-- RUBI 3.4 #24 with the exponent `(m + 1)/n - 1`: the substitution `y = x ^ n`. -/
theorem rule33_corrected_holdsF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) (R : ReciprocalPower P) :
    AntiderivSubstHoldsF I P "x" rule33_corrected.conditions rule33_corrected.body rule33_corrected.result
      rule33_corrected.integrals rule33_corrected.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => K.ne_zero_of_div (hc _ (.head _)))
    fun env hc hn v hv =>
      have hz := reciprocal_int K (hc _ (.head _))
      .mul_right (.mul_right (Carry.power_reciprocal K A R hv hz hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (Agree.power_reciprocal K R hv hz hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
          (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl)
            (by decide)))))) (.var rfl) (by decide))

theorem rule33_corrected_fractional_real : rule33_corrected.HoldsF .real :=
  rule33_corrected_holdsF PowerCalc.real PowerAlg.real ReciprocalPower.real

theorem rule33_corrected_fractional_complex : rule33_corrected.HoldsF .complex :=
  rule33_corrected_holdsF PowerCalc.complex PowerAlg.complex ReciprocalPower.complex

/-- `a + b ln (c (d + e x ^ n) ^ p)`. -/
theorem deriv_ln_binomial {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (L : LogCalc I) (a b : 𝕜) {c d e n p t : 𝕜} (hx : P.powDefined t n) (hu : P.powDefined (d + e * P.pow t n) p)
    (hl : I.lnDefined (c * P.pow (d + e * P.pow t n) p)) :
    HasDerivAt (fun x => a + b * I.ln (c * P.pow (d + e * P.pow x n) p))
      (b * e * n * p * (P.pow t (n + -1) * (d + e * P.pow t n)⁻¹)) t := by
  have h0 := K.ne_zero _ _ hu
  have h1 : HasDerivAt (fun x => d + e * P.pow x n)
      ((d + e * P.pow t n) * (e * (n * P.pow t (n - 1)) * (d + e * P.pow t n)⁻¹)) t :=
    (((K.deriv _ _ hx).const_mul e).const_add d).congr_deriv (by field_simp)
  refine (((deriv_ln_of_logDeriv L (logDeriv_const_mul c (logDeriv_pow K h1 hu)) hl).const_mul b).const_add
    a).congr_deriv ?_
  rw [← sub_eq_add_neg]
  ring

/-- RUBI 3.4 #13, off the branch cuts. -/
theorem rule17_v2fractional_complex : rule17.HoldsFX rule17.heads .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule17.heads])
    (fun E _ => cutThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (Laws.offLog E).pow
    have L := LogCalc.offLog E
    simp [rule17, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (offLogPower E).powDefined v n → (offLogPower E).powDefined v (n + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hg := hcs.2.2.2
    have hy := ne_zero_of_or K h.1.2
    refine ⟨hF.mono fun v w => ⟨⟨shift _ w.1.1.1.1, w.2.1⟩, w.1.1.1.1, .inl (K.ne_zero _ _ w.1.1.1.2)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1⟩, .inl hg⟩, ?_⟩⟩
    exact deriv_ln_over_parts (C := b * e * n * p) hg hy (L.ln _ h.2.1) (logDeriv_linear hy)
      (deriv_ln_binomial K L a b h.1.1.1.1 h.1.1.1.2 h.1.1.2) (hΦ.congr_deriv (by ring))

/-- RUBI 3.4 #13, with `ln |·|` over ℝ. -/
theorem rule17_real_form_v2fractional_real : rule17_real_form.HoldsFX rule17_real_form.heads .real :=
  ⟨by simp [Supported, rule17_real_form.heads], fun E _ env hcs t hF => by
    have K := PowerCalc.realWith E
    have L := LogCalc.realWith E
    simp [rule17_real_form, CondF, DefinedF, evalF, recEnv, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [absDefined_real, ln_abs_real, lnDefined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g,
      env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExt.realWith E).powDefined v n → (PowerExt.realWith E).powDefined v (n + -1) :=
      fun v hv => by simpa using K.shift_defined _ _ (-1) hv
    have hy := ne_zero_of_or K h.2
    refine ⟨hF.mono fun v w => ⟨⟨shift _ w.1.1.1, ne_zero_of_or K w.2⟩, w.1.1.1, .inl (K.ne_zero _ _ w.1.1.2)⟩,
      fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1⟩, .inl hcs⟩, ?_⟩⟩
    exact deriv_ln_over_parts (C := b * e * n * p) hcs hy (Real.hasDerivAt_log hy) (logDeriv_linear hy)
      (deriv_ln_binomial K L a b h.1.1.1 h.1.1.2 h.1.2) (hΦ.congr_deriv (by ring))⟩

end OSR.Rubi.S3_4
