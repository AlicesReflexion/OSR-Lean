module

public import OSR.Rubi.C8.S8_8.Stated
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PowerBase
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.BranchCutPolyLog

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerCalc`) and the
polylogarithm (`PolyLogCalc`, in `OSR.Toolkit.PolyLog`); the statements over ℝ and over ℂ are its
two instances. -/

namespace OSR.Rubi.S8_8

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜}

theorem rule2_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body
      rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨⟨hp, hq⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow_pow (s := n + -1) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hasDerivAt_id' t).fun_mul hL).fun_add (hΦ.const_mul (-(p * q)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rule2_v2fractional_real :
    CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨polyLog_supported_real, fun E hE => rule2_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule2_v2fractional_complex :
    CRule.HoldsFX rule2.heads rule2 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule2_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule3_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body
      rule3.result rule3.integrals := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨⟨hp, hq⟩, hD⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  obtain ⟨-, -, -, hp0, hq0⟩ := hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := (((hasDerivAt_id' t).fun_mul hL).mul_const (q⁻¹ * p⁻¹)).fun_add
    (hΦ.const_mul (-(q⁻¹ * p⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rule3_v2fractional_real :
    CRule.HoldsFX rule3.heads rule3 .real :=
  ⟨polyLog_supported_real, fun E hE => rule3_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule3_v2fractional_complex :
    CRule.HoldsFX rule3.heads rule3 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule3_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule5_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule5.conditions rule5.body
      rule5.result := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨hde, -, -, hp0, he⟩ := hcs
  obtain ⟨⟨hp, hD⟩, hE⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hv := K.ne_of_closed_neg_one hE.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_affine_pow (s := n) K hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)).mul_const (p⁻¹ * e⁻¹)
  refine H.congr_deriv ?_
  have hz : b * (d + e * t) = e * (a + b * t) := by linear_combination hde
  generalize L n _ = l at *
  rw [← div_eq_mul_inv l, eq_div_iff hv]
  field_simp
  linear_combination l * hz

theorem rule5_v2fractional_real :
    CRule.HoldsFX rule5.heads rule5 .real :=
  ⟨polyLog_supported_real, fun E hE => rule5_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule5_v2fractional_complex :
    CRule.HoldsFX rule5.heads rule5 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule5_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule6_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivHoldsUnderF I P "x" rule6.conditions rule6.body
      rule6.result := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨-, -, hp0, hq0⟩ := hcs
  obtain ⟨⟨⟨hp, hq⟩, hD⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)).mul_const (q⁻¹ * p⁻¹)
  refine H.congr_deriv ?_
  field_simp

theorem rule6_v2fractional_real :
    CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨polyLog_supported_real, fun E hE => rule6_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule6_v2fractional_complex :
    CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule6_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule7_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body
      rule7.result rule7.integrals := by
  intro env hcs t hF
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hm, ⟨hp, hq⟩, hD⟩ := hF
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hm' := hm.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hM := K.hasDerivAt_scale hm'.self_of_nhds
  have hL := lc.hasDerivAt_pow_pow (s := n + -1) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := ((hM.fun_mul hL).mul_const ((m + 1)⁻¹ * d⁻¹)).fun_add
    (hΦ.const_mul (-(p * q * (m + 1)⁻¹)))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_one m hdt]
  field_simp
  ring

theorem rule7_v2fractional_real :
    CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨polyLog_supported_real, fun E hE => rule7_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule7_v2fractional_complex :
    CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule7_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule8_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body
      rule8.result rule8.integrals := by
  intro env hcs t hF
  simp [rule8, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨hm, ⟨hp, hq⟩, hD⟩ := hF
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hm' := hm.mono fun _ h => K.defined_add_one h
  have hm1 : m + 1 ≠ 0 := fun h => hcs.1 (by linear_combination h)
  obtain ⟨-, -, -, -, -, -, hp0, hq0⟩ := hcs
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hM := K.hasDerivAt_scale hm'.self_of_nhds
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hM.fun_mul hL).mul_const (q⁻¹ * (p⁻¹ * d⁻¹))).fun_add
    (hΦ.const_mul ((-1 + -m) * (q⁻¹ * p⁻¹)))
  refine H.congr_deriv ?_
  rw [K.pow_add_one m hdt]
  field_simp
  ring

theorem rule8_v2fractional_real :
    CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨polyLog_supported_real, fun E hE => rule8_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule8_v2fractional_complex :
    CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule8_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule4_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body
      rule4.result rule4.integrals := by
  intro env _ t hF
  simp [rule4, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule4_v2fractional_real :
    CRule.HoldsFX rule4.heads rule4 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule4_holdsF (PolyLogCalc.real hE)⟩

theorem rule4_v2fractional_complex :
    CRule.HoldsFX rule4.heads rule4 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule4_holdsF (PolyLogCalc.complex hE)⟩

theorem rule9_holdsF (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body
      rule9.result rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom] at hF ⊢
  exact hF

theorem rule9_v2fractional_real :
    CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨polyLog_supported_real, fun _ hE => rule9_holdsF (PolyLogCalc.real hE)⟩

theorem rule9_v2fractional_complex :
    CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨polyLog_supported_complex, fun _ hE => rule9_holdsF (PolyLogCalc.complex hE)⟩

/-- RUBI 8.8 #9, strengthened: `p` is free of `x`, and `p ≠ 0` and `q ≠ 0` are appended. -/
def rule10_nondegenerate : CRule where
  id := "integration.rubi_8_8_r9_nondegenerate"; legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.var "n"), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.var "r")) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "r")) (.pow (.app2 .mul (.var "p") (.var "q")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "p"))) (.var "q")))]))) (.pow (.var "x") (.int (-1)))))]
  independent := ["c", "m", "r", "n", "a", "b", "p", "q"]
  conditions := [.gt (.var "r") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "m")))]
  priority := 208024
  description := "RUBI 8.8 #9"
  provenance := migrated "rubi:8 Special functions/8.8 Polylogarithm function:9" "8 Special functions/8.8 Polylogarithm function.m#9"

/-- The heads `rule10_nondegenerate` uses, with their registered meanings. -/
noncomputable def rule10_nondegenerate.heads : List OSR.HeadSem := rule10.heads

theorem rule10_nondegenerate_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P)
    (G : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
      rule10_nondegenerate.result rule10_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "m" = m, env "r" = r, env "n" = n, env "a" = a, env "b" = b, env "p" = p, env "q" = q at *
  obtain ⟨-, hp0, hq0, -⟩ := hcs
  obtain ⟨⟨⟨⟨hm, hl⟩, hr⟩, ⟨hp, hq⟩, hD⟩, hx⟩ := hF
  have ht := K.ne_zero _ _ hp.self_of_nhds
  have hr' := hr.mono fun _ h => K.defined_add_neg_one h
  have hln := K.ne_zero _ _ hr.self_of_nhds
  have hcm := G.ln_ne _ hl.self_of_nhds
  have hc := left_ne_zero_of_mul hcm
  have hxm := right_ne_zero_of_mul hcm
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hR := K.hasDerivAt_comp' (f := fun v => I.ln (c * P.pow v m)) hr.self_of_nhds
    (chain (f := fun v => c * P.pow v m) (G.ln _ hl.self_of_nhds)
      ((K.hasDerivAt_var hm.self_of_nhds).const_mul c))
  have hL := lc.hasDerivAt_pow_pow (s := n) K hp.self_of_nhds hq.self_of_nhds
    hD.self_of_nhds (A.ne_zero _ _ hq.self_of_nhds)
  have H := ((hR.fun_mul hL).mul_const (q⁻¹ * p⁻¹)).fun_add
    (hΦ.const_mul (-(m * r * (q⁻¹ * p⁻¹))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one r hln]
  field_simp
  ring

theorem rule10_nondegenerate_v2fractional_real :
    CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .real :=
  ⟨polyLog_supported_real, fun E hE => rule10_nondegenerate_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (LogCalc.realWith E)⟩

/-- Off the branch cut of `ln(c x^m)`, over ℂ. -/
theorem rule10_nondegenerate_v2fractional_complex :
    CRule.HoldsFX rule10_nondegenerate.heads rule10_nondegenerate .complex :=
  holdsFX_offCut (by decide) polyLog_supported_complex (fun _ _ => cutThin_of_moves (by decide))
    fun E hE => rule10_nondegenerate_holdsF (Laws.offLog E).pow (PolyLogCalc.offLog hE)
      (Laws.offLog E).alg (LogCalc.offLog E)

theorem rule11_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body
      rule11.result rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hD⟩ := hF
  have hu := K.ne_zero _ _ hp.self_of_nhds
  have hu' := hp.mono fun x hx => (Or.inl (K.ne_zero _ _ hx) :
    ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1))
  refine ⟨by tauto, fun Φ hΦ hΨ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_affine_pow (s := n + -1) K hp.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hp.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have H := (((hasDerivAt_id' t).fun_mul hL).fun_add (hΦ.const_mul (-p))).fun_add
    (hΨ.const_mul (a * p))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  field_simp
  ring

theorem rule11_v2fractional_real :
    CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨polyLog_supported_real, fun E hE => rule11_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E)⟩

theorem rule11_v2fractional_complex :
    CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule11_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E)⟩

theorem rule18_holdsF [CharZero 𝕜] (K : PowerCalc I P) (lc : PolyLogCalc I L D) :
    AntiderivHoldsUnderF I P "x" rule18.conditions rule18.body
      rule18.result := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "e" = e at *
  obtain rfl : e = -c := by linear_combination hcs.1
  obtain ⟨⟨hl, hD⟩, hx⟩ := hF
  have ht := K.ne_of_closed_neg_one hx.self_of_nhds
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, ?_⟩
  have hL := lc.hasDerivAt_mul (g := fun v => v) (s := 1) hD.self_of_nhds ht (hasDerivAt_id' t)
  rw [one_add_one_eq_two, lc.one _ hD.self_of_nhds] at hL
  have H := ((hL.fun_pow 2).mul_const (2 : 𝕜)⁻¹).fun_neg
  simp only [K.pow_two]
  refine H.congr_deriv ?_
  rw [show 1 + -c * t = 1 - c * t by ring]
  push_cast
  field_simp

theorem rule18_v2fractional_real :
    CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨polyLog_supported_real, fun E hE => rule18_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)⟩

theorem rule18_v2fractional_complex :
    CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule18_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)⟩

theorem rule19_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body
      rule19.result rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h at *
  refine ⟨by tauto, fun Φ hΦ hΨ => ?_⟩
  refine ((hΦ.const_mul g).fun_add (hΨ.const_mul h)).congr_deriv ?_
  ring

theorem rule19_v2fractional_real :
    CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨polyLog_supported_real, fun E hE => rule19_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)⟩

theorem rule19_v2fractional_complex :
    CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule19_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)⟩

theorem rule25_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P)
    (B : BaseLog I P) :
    AntiderivHoldsUnderF I P "x" rule25.conditions rule25.body
      rule25.result := by
  intro env hcs t hF
  simp [rule25, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, hc, hb, hp0, hF1⟩ := hcs
  obtain ⟨⟨hE, hp⟩, hD⟩ := hF
  obtain ⟨hF0, hl⟩ := B hc hb hF1 hE
  refine ⟨by tauto, ?_⟩
  have H := (lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))
  refine H.congr_deriv ?_
  field_simp

theorem rule25_v2fractional_real :
    CRule.HoldsFX rule25.heads rule25 .real :=
  ⟨polyLog_supported_real, fun E hE => rule25_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (BaseLog.realWith E)⟩

theorem rule25_v2fractional_complex :
    CRule.HoldsFX rule25.heads rule25 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule25_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E) (BaseLog.complexWith E)⟩

theorem rule26_holdsF (K : PowerCalc I P) (lc : PolyLogCalc I L D) (A : PowerAlg I P)
    (B : BaseLog I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body
      rule26.result rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, recEnv, lc.head, lc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "d" = d, env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, hc, hb, hp0, hF1⟩ := hcs
  obtain ⟨hm, ⟨hE, hp⟩, hD⟩ := hF
  obtain ⟨hF0, hl⟩ := B hc hb hF1 hE
  have hu := K.ne_zero _ _ hm.self_of_nhds
  have hm' := hm.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hL := lc.hasDerivAt_exp_pow (s := n) K A hF0 hp.self_of_nhds hD.self_of_nhds
  have H := (((K.hasDerivAt_affine hm.self_of_nhds).fun_mul hL).mul_const
    ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹)))).fun_add
    (hΦ.const_mul (-(f * m * ((I.ln F)⁻¹ * (p⁻¹ * (c⁻¹ * b⁻¹))))))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    beta_reduce; ring)
  rw [K.pow_add_neg_one m hu]
  field_simp
  ring

theorem rule26_v2fractional_real :
    CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨polyLog_supported_real, fun E hE => rule26_holdsF (PowerCalc.realWith E) (PolyLogCalc.real hE)
    (PowerAlg.realWith E) (BaseLog.realWith E)⟩

theorem rule26_v2fractional_complex :
    CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨polyLog_supported_complex, fun E hE => rule26_holdsF (PowerCalc.complexWith E) (PolyLogCalc.complex hE)
    (PowerAlg.complexWith E) (BaseLog.complexWith E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.polyLog], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ, Heads.polyLog], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

end OSR.Rubi.S8_8
