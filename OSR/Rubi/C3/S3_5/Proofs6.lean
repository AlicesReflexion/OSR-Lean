module

public import OSR.Registry
public import OSR.Rubi.C3.S3_5.Stated5
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.PolyLogArcs
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md)

`Li₂(1 - v)` for a function `v` of `x`, over ℝ. -/

namespace OSR.Rubi.S3_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.5 #33, in any interpretation with these laws. -/
theorem rule1_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hD : ReadsDerivative I)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivHoldsUnderF I P "x" rule1.conditions rule1.body rule1.result := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, pl.head, pl.dom,
    K.pow_neg_one, hD.val, hD.dom, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere] at hcs hF ⊢
  generalize env "q" = q at *
  obtain ⟨⟨⟨-, hd1, hv⟩, -, h1⟩, -, hL⟩ := hF
  have hL' : ∀ᶠ x in 𝓝 t, 1 + -I.ext.fn "v" [x] ∈ DLis := hL.mono fun x h => by
    rw [← sub_eq_add_neg]; exact (hln _ h).2.1
  have h0 : 1 + -I.ext.fn "v" [t] ≠ 0 := h1.self_of_nhds.elim id (K.ne_zero _ _)
  have H := pl.comp (s := 1) (w := fun x => 1 + -I.ext.fn "v" [x])
    (ρ := -deriv (fun v => I.ext.fn "v" [v]) t * (1 + -I.ext.fn "v" [t])⁻¹) hL'.self_of_nhds h0
    ((hv.self_of_nhds.hasDerivAt.fun_neg.const_add 1).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "v" [t]) =
    I.ext.fn "v" [t] by ring] at H
  exact ⟨⟨hd1, hL'⟩, (H.const_mul q).congr_deriv (by ring)⟩

/-- RUBI 3.5 #33, over ℝ. -/
theorem rule1_v2fractional_real : CRule.HoldsFX rule1.heads rule1 .real :=
  ⟨by simp [Supported, rule1.heads, Heads.polyLog, Heads.derivative],
    fun E hE => rule1_holdsF (PowerCalc.realWith E) (PolyLogCalc.real (hE.single (by simp [rule1.heads])))
      (readsDerivative_real (by simp [rule1.heads]) hE)
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 from by linarith [show 0 < z from hz],
        Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)⟩

/-- RUBI 3.5 #34, in any interpretation with these laws. -/
theorem rule2_holdsF [CharZero 𝕜] (K : PowerCalc I P) (pl : PolyLogCalc I Lis DLis)
    (hD : ReadsDerivative I) (hd : ReadsDifferentiable I)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, evalBodies, recEnv, pl.head, pl.dom,
    K.pow_neg_one, hd _, hD.val, hD.dom, evalFns, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "q" = q at *
  obtain ⟨-, ⟨-, hdu⟩, -⟩ := hcs
  obtain ⟨⟨⟨hu, hlu⟩, hd1, hL⟩, ⟨-, -, hv⟩, -, h1⟩ := hF
  have hL' : ∀ᶠ x in 𝓝 t, 1 + -I.ext.fn "v" [x] ∈ DLis := hL.mono fun x h => by
    rw [← sub_eq_add_neg]; exact (hln _ h).2.1
  have h0 : 1 + -I.ext.fn "v" [t] ≠ 0 := h1.self_of_nhds.elim id (K.ne_zero _ _)
  have H := pl.comp (s := 1) (w := fun x => 1 + -I.ext.fn "v" [x])
    (ρ := -deriv (fun v => I.ext.fn "v" [v]) t * (1 + -I.ext.fn "v" [t])⁻¹) hL'.self_of_nhds h0
    ((hv.self_of_nhds.hasDerivAt.fun_neg.const_add 1).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "v" [t]) =
    I.ext.fn "v" [t] by ring] at H
  have hu' : ∀ᶠ x in 𝓝 t, DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) x :=
    hu.eventually_nhds.mono fun x h => hdu x h
  have hu0 : ∀ᶠ x in 𝓝 t, ¬I.ext.fn "u" [x] = 0 ∨ P.powDefined (I.ext.fn "u" [x]) (-1) :=
    hlu.mono fun x h => .inl (hln _ h).1
  have hu1 : ∃ x, I.ext.fnDefined "u" [x] := ⟨t, hu.self_of_nhds⟩
  have HU := (hln _ hlu.self_of_nhds).2.2.comp t hu'.self_of_nhds.hasDerivAt
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((((HU.const_mul b).const_add a).const_mul q).fun_mul H |>.fun_add
    (H1.const_mul b).fun_neg).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- RUBI 3.5 #34, over ℝ. -/
theorem rule2_v2fractional_real : CRule.HoldsFX rule2.heads rule2 .real :=
  ⟨by simp [Supported, rule2.heads, Heads.polyLog, Heads.derivative, Heads.differentiable],
    fun E hE => rule2_holdsF (PowerCalc.realWith E) (PolyLogCalc.real (hE.single (by simp [rule2.heads])))
      (readsDerivative_real (by simp [rule2.heads]) hE)
      (readsDifferentiable_real (by simp [rule2.heads]) hE)
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 from by linarith [show 0 < z from hz],
        Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)⟩

end

end OSR.Rubi.S3_5

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S3_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule11_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := a + b * I.ln (c * P.pow (I.ext.fn "P" [x]
      * (I.ext.fn "Q" [x])⁻¹) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c
      * P.pow (I.ext.fn "P" [x] * (I.ext.fn "Q" [x])⁻¹) p)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, hp1.1⟩, H4, H5, H6⟩, ?_⟩
  ring

theorem rule11_v2fractional_real : CRule.HoldsFX rule11.heads rule11 .real :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ], fun E _ => rule11_linear (Laws.realWith E)⟩

theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  ⟨by simp [Supported, rule11.heads, Heads.polyQ], fun E _ => rule11_linear (Laws.complexWith E)⟩

theorem rule12_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12⟩

theorem rule12_v2fractional_real : CRule.HoldsFX rule12.heads rule12 .real :=
  ⟨by simp [Supported, rule12.heads, Heads.polyQ], fun E _ => rule12_linear (Laws.realWith E)⟩

theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  ⟨by simp [Supported, rule12.heads, Heads.polyQ], fun E _ => rule12_linear (Laws.complexWith E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I)
    (hi : Invertible I.ln I.lnDefined)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) :
    AntiderivRecHoldsF I P "x" rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.reduction_near (derivative% rule32) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule32, List.cons_append, List.nil_append, Conds, CondVal, CondF, Doms, Dom, val,
      withHoles,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, Smooth,
    evalF, evalArgsF, evalBodies, evalFns, eval, evalArgs, Defined, DefinedArgs, DefinedArgsF,
        DefinedF,
    DefinedSomewhere, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have hN1 := hN.mono fun _ h => h.1
  obtain ⟨k1, k2⟩ := rd.at hN1 ((dd _).1 hc.2 x hN1)
  have h0 := lc.ln_ne _ hF.2
  refine ⟨⟨k1, hF.1, h0⟩, ⟨hF, ⟨k2, hN1⟩, FnDeriv.ln lc hF.2 rfl⟩, ?_⟩
  ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rule32_reduction (.realWith E) (LogCalc.realWith E) (.lnReal E)
      (readsDerivative_real (by simp [rule32.heads]) hE) (readsDifferentiable_real (by simp
          [rule32.heads]) hE)⟩

end

end OSR.Rubi.S3_5
