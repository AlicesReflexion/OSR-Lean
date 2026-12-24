module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Rubi.C3.S3_1_5.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md)

Rules with `PolyLog[k, e x^q]` (`PolyLogCalc`, in `OSR.Toolkit.PolyLog`).  Over ℂ the integrands of
#38 and #39 are also defined where `c x^n` is on the branch cut of `ln`, and there the logarithm in
the result has no derivative; so those two proofs are over ℝ only. -/

namespace OSR.Rubi.S3_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule54_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule54.conditions rule54.body
      rule54.result rule54.integrals := by
  intro env _ t hF
  simp [rule54, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule54_v2fractional_real :
    CRule.HoldsFX rule54.heads rule54 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule54_holdsF (PolyLogCalc.real hE)⟩

theorem rule54_v2fractional_complex :
    CRule.HoldsFX rule54.heads rule54 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule54_holdsF (PolyLogCalc.complex hE)⟩

theorem rule55_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (A : PowerAlg I P) (G : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule55.conditions rule55.body
      rule55.result rule55.integrals := by
  intro env hcs t hF
  simp [rule55, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨-, -, hq0, -⟩ := hcs
  obtain ⟨⟨⟨hq, hD⟩, ⟨hn, hl⟩, hp⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hcn := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcn
  have hxn := right_ne_zero_of_mul hcn
  have hlog : HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * n / t) t := by
    refine (((chain (f := fun v => c * P.pow v n) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_var hn.self_of_nhds).const_mul c)).const_mul b).const_add a).congr_deriv ?_
    field_simp
  have hp' := hp.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow (s := k) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hL.fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n))
    hp.self_of_nhds hlog)).mul_const q⁻¹).fun_add (hΦ.const_mul (-(b * n * p * q⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one p hu]
  field_simp
  ring

theorem rule55_v2fractional_real :
    CRule.HoldsFX rule55.heads rule55 .real :=
  ⟨polyLog_supported_real, fun E hE => rule55_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (LogCalc.realWith E)⟩

theorem rule56_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D)
    (A : PowerAlg I P) (G : LogCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule56.conditions rule56.body
      rule56.result rule56.integrals := by
  intro env hcs t hF
  simp [rule56, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hp1, -, -, hb, -, hn0⟩ := hcs
  obtain ⟨⟨⟨hq, hD⟩, ⟨hn, hl⟩, hp⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hcn := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcn
  have hxn := right_ne_zero_of_mul hcn
  have hlog : HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * n / t) t := by
    refine (((chain (f := fun v => c * P.pow v n) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_var hn.self_of_nhds).const_mul c)).const_mul b).const_add a).congr_deriv ?_
    field_simp
  have hp' := hp.mono fun _ h => K.defined_add_one h
  have hp0 : p + 1 ≠ 0 := fun h => oc.ne _ _ hp1 (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hL.fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * I.ln (c * P.pow v n))
    hp'.self_of_nhds hlog)).mul_const ((p + 1)⁻¹ * (n⁻¹ * b⁻¹))).fun_add
    (hΦ.const_mul (-(q * ((p + 1)⁻¹ * (n⁻¹ * b⁻¹)))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_one p hu]
  field_simp
  ring

theorem rule56_v2fractional_real :
    CRule.HoldsFX rule56.heads rule56 .real :=
  ⟨polyLog_supported_real, fun E hE => rule56_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (LogCalc.realWith E) ⟨OrdCalc.real.ne, OrdCalc.real.trans⟩⟩

theorem rule58_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule58.conditions rule58.body
      rule58.result rule58.integrals := by
  intro env _ t hF
  simp [rule58, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule58_v2fractional_real :
    CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule58_holdsF (PolyLogCalc.real hE)⟩

theorem rule58_v2fractional_complex :
    CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule58_holdsF (PolyLogCalc.complex hE)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule55` over ℂ, off the branch cuts. -/
theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex :=
  holdsFX_offCut (by decide) polyLog_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule55]) (by simp [rule55])
      (by decide) (by decide))
    fun E hE => rule55_holdsF (Laws.offLog E).pow (PolyLogCalc.offLog hE) (Laws.offLog E).alg
      (LogCalc.offLog E)

/-- `rule56` over ℂ, off the branch cuts. -/
theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex :=
  holdsFX_offCut (by decide) polyLog_supported_complex
    (fun E _ => cutThin_mul_pow (by decide) (by decide) (by simp [rule56]) (by simp [rule56])
      (by decide) (by decide))
    fun E hE => rule56_holdsF (Laws.offLog E).pow (PolyLogCalc.offLog hE) (Laws.offLog E).alg
      (LogCalc.offLog E) (OrdCalc.offLog E)

end

end OSR.Rubi.S3_1_5
