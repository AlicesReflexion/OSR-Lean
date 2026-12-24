module

public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.CosecantReduction
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.InverseHyperbolicTangent
public import OSR.Toolkit.LogarithmDerivatives
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.1.1 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_1_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule15` with a change: ln(x) becomes ln|x|. Without it: the printed result contains ln(x),
which has no value over ℝ where x is negative, although the integrand has one. -/
def rule15_corrected : CRule := {rule15 with
  id := rule15.id ++ "_corrected"
  result := (.app2 .mul (.var "a") (.app1 .ln (.app1 .abs (.var "x"))))}

theorem rule15_corrected_fractional_real : rule15_corrected.HoldsF .real := by
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" rule15_corrected.conditions rule15_corrected.body rule15_corrected.result
  intro env hcs t hF
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by simpa [rule15_corrected, rule15, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using hv
  refine ⟨hx.mono fun v hv => by simpa [rule15_corrected, rule15, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using hv, ?_⟩
  have d := (Real.hasDerivAt_log hx.self_of_nhds).const_mul (env "a")
  simpa [rule15_corrected, rule15, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using d

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `listRule1` with a change: ln(x) becomes ln|x|. Without it: the printed result contains ln(x),
which has no value over ℝ where x is negative, although the integrand has one. -/
def listRule1_corrected : CRule := {listRule1 with
  id := listRule1.id ++ "_corrected"
  result := (.app1 .ln (.app1 .abs (.var "x")))}

theorem listRule1_corrected_fractional_real : listRule1_corrected.HoldsF .real := by
  change AntiderivHoldsUnderF Interp.real PowerExt.real "x" listRule1_corrected.conditions listRule1_corrected.body listRule1_corrected.result
  intro env hcs t hF
  have hx : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by simpa [listRule1_corrected, listRule1, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using hv
  refine ⟨hx.mono fun v hv => by simpa [listRule1_corrected, listRule1, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using hv, ?_⟩
  have d := Real.hasDerivAt_log hx.self_of_nhds
  simpa [listRule1_corrected, listRule1, recEnv, RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_sq, RealRule.def_root, RealRule.def_funs, def_ln, def_abs, evalF,
      RealRule.casts, RealRule.pow_eq, RealRule.evals, eval_ln_abs] using d

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule26` with a change: x^(n p) becomes |x|^(n p), in the coefficient and in the integral that
remains. The condition is that p is not an integer; the other tests are not needed. Without it: for
x < 0 and an even n the integrand has a value, but x^(n p) has none over ℝ if n p is not an integer,
and otherwise the quotient (a xⁿ)^p/x^(n p) can change its sign at 0. -/
def rule26_corrected : CRule := {rule26 with
  id := rule26.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))))]
  conditions := [.nint (.var "p")]}

theorem rule26_corrected_fractional_real : rule26_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule26_corrected, rule26,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc ⟨k, hk⟩
    generalize env "a" = a, env "n" = n, env "p" = p at *
    simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined,
      true_and, and_true] at hF ⊢
    obtain ⟨ha, hx, e⟩ := rpow_monomial hp hF.1 hF.2
    have h1 := Real.rpow_pos_of_pos hx (n * p)
    refine ⟨.inl hx, ⟨hF, .inl hx, h1.ne'⟩, ?_⟩
    rw [inv_mul_cancel_right₀ h1.ne']
  · simp only [rule26_corrected, rule26,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc ⟨k, hk⟩
    generalize env "a" = a, env "n" = n, env "p" = p at *
    simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined,
      true_and, and_true] at hF hG ⊢
    obtain ⟨-, hx, e⟩ := rpow_monomial hp hF.1 hF.2
    obtain ⟨-, hy, l⟩ := rpow_monomial hp hG.1 hG.2
    rw [e, l, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hx _).ne',
      mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hy _).ne']

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule37` with a change: the factor (a x)^(i p) becomes |a x|^(i p), in the coefficient and in
the integral that remains, which is now that of u (a x)^m |a x|^(i p). The conditions are that p is
not an integer, and a ≠ 0; the other tests are not needed. Without it: for x < 0 and an even i the
integrand has a value, but (a x)^(i p) has none over ℝ if i p is not an integer. -/
def rule37_corrected : CRule := {rule37 with
  id := rule37.id ++ "_corrected"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.app2 .mul (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "a") (.var "x"))) (.app2 .mul (.var "i") (.var "p"))))))]
  conditions := [.nint (.var "p"), .ne (.var "a") (.int 0)]}

theorem rule37_corrected_fractional_real : rule37_corrected.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule37_corrected, rule37,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc.1 ⟨k, hk⟩
    generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p, env "u" = u at *
    simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined,
      true_and, and_true] at hF ⊢
    obtain ⟨hb, hx, e⟩ := rpow_monomial hp hF.2.1 hF.2.2
    have hax : 0 < |a * x| := by rw [abs_mul]; exact mul_pos (abs_pos.2 hc.2) hx
    have h1 := Real.rpow_pos_of_pos hax (i * p)
    refine ⟨⟨hF.1, .inl hax⟩, ⟨hF.2, .inl hax, h1.ne'⟩, ?_⟩
    generalize |a * x| ^ (i * p) = X at *
    field_simp
  · simp only [rule37_corrected, rule37,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    have hp : ¬ ∃ k : ℤ, env "p" = k := by
      rintro ⟨k, hk⟩
      exact hc.1 ⟨k, hk⟩
    generalize env "a" = a, env "b" = b, env "i" = i, env "m" = m, env "p" = p, env "u" = u at *
    simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_abs, real_abs_defined,
      true_and, and_true] at hF hG ⊢
    obtain ⟨-, hx, e⟩ := rpow_monomial hp hF.2.1 hF.2.2
    obtain ⟨-, hy, l⟩ := rpow_monomial hp hG.2.1 hG.2.2
    have h1 := Real.rpow_pos_of_pos hx (i * p)
    have h2 := Real.rpow_pos_of_pos hy (i * p)
    have h3 := Real.rpow_pos_of_pos (abs_pos.2 hc.2) (i * p)
    rw [e, l, abs_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    field_simp

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule26` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of the
power x^(n p), although the integrand is differentiable there. -/
def rule26_offCut : CRule := {rule26 with
  id := rule26.id ++ "_off_cut"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.var "x")]}

/-- The heads `rule26_offCut` uses, with their registered meanings. -/
def rule26_offCut.heads : List OSR.HeadSem := []

theorem rule26_offCut_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.app2 .mul (.var "n") (.var "p")))) rule26_offCut.body)
      rule26_offCut.result rule26_offCut.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule26_offCut)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rule26_offCut, rule26, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "n" = n, env "p" = p, env "a" = a at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n * p + -1) (r := P.pow x (n * p) * x⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hp3 := L.shift (v := a * P.pow x n) (e := p + -1) (r := P.pow (a * P.pow x n) p * (a * P.pow x n)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp3.2, and_true]
  refine ⟨H3, ⟨⟨H4, H5⟩, H3, (L.pow_ne H3)⟩, fun ψ => ?_⟩
  have hx1 : P.pow x (n * p) ≠ 0 := (L.pow_ne H3)
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow x (n * p) = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X2) p = X3 at *
  field_simp
  ring

theorem rule26_offCut_v2fractional_complex : CRule.HoldsFX rule26_offCut.heads rule26_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule26_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule26_offCut_reduction (.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedF], by simp [DefinedF], .inr (.inl (hv _ (by simp [rule26_offCut])))⟩)
      exact h1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule37` with a change: only points x are taken where a x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of the
power (a x)^(i p), although the integrand is differentiable there. -/
def rule37_offCut : CRule := {rule37 with
  id := rule37.id ++ "_off_cut"
  conditions := [.ne (.var "u") (.int 0), .ne (.var "a") (.int 0), .ne (.var "m") (.int 0), .ne (.var "b") (.int 0), .ne (.var "i") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.var "x"))]}

/-- The heads `rule37_offCut` uses, with their registered meanings. -/
def rule37_offCut.heads : List OSR.HeadSem := []

theorem rule37_offCut_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .mul (.var "i") (.var "p")))) rule37_offCut.body)
      rule37_offCut.result rule37_offCut.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule37_offCut)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rule37_offCut, rule37, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "i" = i, env "p" = p, env "u" = u, env "m" = m, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := i + -1) (r := P.pow x i * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a * x) (e := i * p + -1) (r := P.pow (a * x) (i * p) * (a * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift₂ (v := a * x) (e := m + i * p) (r := P.pow (a * x) (i * p) * P.pow (a * x) m) 1 1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hp4 := L.shift (v := b * P.pow x i) (e := p + -1) (r := P.pow (b * P.pow x i) p * (b * P.pow x i)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp4.2, and_true]
  refine ⟨hp3.1, ⟨⟨H8, H9⟩, H6, (L.pow_ne H6)⟩, fun ψ => ?_⟩
  have hx1 : P.pow (a * x) (i * p) ≠ 0 := (L.pow_ne H6)
  have hx2 : P.pow x i ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a * x) (i * p) = X1 at *
  generalize P.pow (a * x) m = X2 at *
  generalize P.pow x i = X3 at *
  generalize P.pow (b * X3) p = X4 at *
  field_simp
  ring

theorem rule37_offCut_v2fractional_complex : CRule.HoldsFX rule37_offCut.heads rule37_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule37_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule37_offCut_reduction (.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedF], by simp [DefinedF], .inr (.inl (hv _ (by simp [rule37_offCut])))⟩)
      exact h1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule15` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of ln(x),
although the integrand is differentiable there. -/
def rule15_offCut : CRule := {rule15 with
  id := rule15.id ++ "_off_cut"
  conditions := [.ne (.var "a") (.int 0)]
  offCutComplex := [(.var "x")]}

/-- The heads `rule15_offCut` uses, with their registered meanings. -/
def rule15_offCut.heads : List OSR.HeadSem := []

theorem rule15_offCut_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule15_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.var "x"))) rule15_offCut.body)
      rule15_offCut.result rule15_offCut.integrals := by
  refine L.reduction (derivative% rule15_offCut) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15_offCut, rule15, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  refine ⟨⟨H2, fun _ => FnDeriv.ln lc H2 rfl⟩, ?_⟩
  ring

theorem rule15_offCut_v2fractional_complex : CRule.HoldsFX rule15_offCut.heads rule15_offCut .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, rule15_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule15_offCut_reduction (.offLog E) (LogCalc.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedF], hv _ (by simp [rule15_offCut])⟩)
      exact by
        have h2 := h1.2 (fun _ _ => 0) (by simp [rule15_offCut, rule15])
        simpa [recEnv, rule15_offCut, rule15] using h2

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `listRule1` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of ln(x),
although the integrand is differentiable there. -/
def listRule1_offCut : CRule := {listRule1 with
  id := listRule1.id ++ "_off_cut"
  offCutComplex := [.var "x"]}

/-- The heads `listRule1_offCut` uses, with their registered meanings. -/
def listRule1_offCut.heads : List OSR.HeadSem := []

theorem listRule1_offCut_v2fractional_complex :
    CRule.HoldsFX listRule1_offCut.heads listRule1_offCut .complex :=
  holdsFX_offCut_result (by decide) (by simp [Supported, listRule1_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide)) fun E _ env hc t hF he => by
      have h1 : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := he.mono fun v hv => by
        simpa [evalF, listRule1_offCut, listRule1] using hv (.var "x") (by simp [listRule1_offCut])
      refine ⟨h1.mono fun v hv => ⟨trivial, by
        change Function.update env listRule1_offCut.x v "x" ∈ Complex.slitPlane
        simpa [listRule1_offCut, listRule1] using hv⟩, ?_⟩
      have h2 := (LogCalc.offLog E).ln t h1.self_of_nhds
      have h3 : evalF (offLog E) (offLogPower E) (Function.update env "x" t) listRule1.body =
          t⁻¹ := by
        have K := (Laws.offLog E).pow
        simp [listRule1, evalF, K.pow_neg_one]
      change HasDerivAt _ (evalF (offLog E) (offLogPower E) (Function.update env "x" t) listRule1.body) t
      rw [h3]
      simpa [listRule1_offCut, listRule1, evalF] using h2

end OSR.Rubi.S1_1_1_1
