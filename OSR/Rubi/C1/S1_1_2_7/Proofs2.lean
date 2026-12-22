module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_2_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.real, recEnv, substEnv,
    substAt, List.lookup, _root_.OSR.Fn.sec, _root_.OSR.Fn.csc, _root_.OSR.Fn.coth, _root_.OSR.Fn.csch, _root_.OSR.Fn.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.7 #35: rewriting as the same integral. -/
theorem rubi1127r35_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule26.conditions
      rule26.body rule26.result
      rule26.integrals := by
  intro env hcs t hF
  simp [rule26, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rule26_fractional_real : rule26.HoldsF .real :=
  rubi1127r35_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule26_fractional_complex : rule26.HoldsF .complex :=
  rubi1127r35_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.7 #37: rewriting as the same integral. -/
theorem rubi1127r37_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions
      rule28.body rule28.result
      rule28.integrals := by
  intro env hcs t hF
  simp [rule28, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule28_fractional_real : rule28.HoldsF .real :=
  rubi1127r37_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule28_fractional_complex : rule28.HoldsF .complex :=
  rubi1127r37_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.2.7 #44: rewriting as the same integral. -/
theorem rubi1127r44_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule35.conditions
      rule35.body rule35.result
      rule35.integrals := by
  intro env hcs t hF
  simp [rule35, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rule35_fractional_real : rule35.HoldsF .real :=
  rubi1127r44_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule35_fractional_complex : rule35.HoldsF .complex :=
  rubi1127r44_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1127r49` with the condition `a ≠ 0`. -/
def rule40_nondegenerate : CRule :=
  { rule40 with
    id := rule40.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.7 #49: lowering `n` by 1 and raising `p` by 1. -/
theorem rubi1127r49Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule40_nondegenerate.conditions
      rule40_nondegenerate.body
        rule40_nondegenerate.result
      rule40_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule40_nondegenerate, rule40, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp' (f := fun v => c + d * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_shift hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rule40_nondegenerate_fractional_real : rule40_nondegenerate.HoldsF .real
  :=
  rubi1127r49Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule40_nondegenerate_fractional_complex : rule40_nondegenerate.HoldsF
  .complex :=
  rubi1127r49Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1127r45` with the conditions `n + 1 ≠ 0` and `b c^2 + a d^2 ≠ 0`. -/
def rule36_nondegenerate : CRule :=
  { rule36 with
    id := rule36.id ++ "_nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .gt (.var "p") (.int 0)] ++ [.ne (.app2 .add (.var "n") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.7 #45: raising `n` by 2 and lowering `p` by 1. -/
theorem rubi1127r45Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule36_nondegenerate.conditions
      rule36_nondegenerate.body
        rule36_nondegenerate.result
      rule36_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule36_nondegenerate, rule36, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_shift hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (n + 2) = P.pow (c + d * t) n * (c + d * t) ^ 2 :=
    K.pow_shift hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (c + d * t) (n + 2) = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : b * c ^ 2 + a * d ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rule36_nondegenerate_fractional_real : rule36_nondegenerate.HoldsF .real
  :=
  rubi1127r45Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule36_nondegenerate_fractional_complex : rule36_nondegenerate.HoldsF
  .complex :=
  rubi1127r45Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule30` where the denominators of the result are not zero. -/
def rule30_nondegenerate : CRule := {rule30 with
  id := rule30.id ++ "_nondegenerate"
  conditions := rule30.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)]}

theorem rule30_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule30_nondegenerate.conditions rule30_nondegenerate.body
        rule30_nondegenerate.result rule30_nondegenerate.integrals := by
  refine L.reduction (derivative% rule30_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule30_nondegenerate, rule30, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (k1 + 1) = (c + d * x) ^ k1 * (c + d
      * x) := zpow_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) + 1) (r := (c + d * x) ^ k1 * (c + d
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := c + d * x) (e := (k1 : 𝕜) + 1 + -1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d ^ 2 + b * c ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : ((k1 : 𝕜) + 1) * (b * c ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show ((k1 : 𝕜) + 1) * (b * c ^ 2 + a * d ^ 2) = ((k1 : 𝕜) + 1) * (a * d ^ 2 + b
        * c ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : b * c ^ 2 + a * d ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp2.1, H7⟩, ⟨⟨hp2.1, hn3⟩, hn4⟩, ?_⟩
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize (c + d * x) ^ k1 = X1 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  generalize eD2 : b * c ^ 2 + a * d ^ 2 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule30_nondegenerate_fractional_real : rule30_nondegenerate.HoldsF .real :=
    rule30_nondegenerate_reduction Laws.real .real

theorem rule30_nondegenerate_fractional_complex : rule30_nondegenerate.HoldsF .complex :=
    rule30_nondegenerate_reduction Laws.complex .complex

theorem rule31_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule31.conditions rule31.body rule31.result rule31.integrals := by
  refine L.reduction (derivative% rule31) rfl (by decide) fun env hc x hF => ?_
  simp only [rule31, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1 * 1 + -1) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1 * 2) (r := P.pow (c + d * x) n * ((c + d
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : b * (n + -1 * 1) ≠ 0 := by
    rw [show b * (n + -1 * 1) = (n - 1) * b by ring]
    exact mul_ne_zero (hn1) (H4)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨hp1.1, hn2⟩, H4⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + -1 * 1 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule31_fractional_real : rule31.HoldsF .real := rule31_reduction Laws.real .real

theorem rule31_fractional_complex : rule31.HoldsF .complex := rule31_reduction Laws.complex .complex

/-- `rule32` where the denominators of the result are not zero. -/
def rule32_nondegenerate : CRule := {rule32 with
  id := rule32.id ++ "_nondegenerate"
  conditions := rule32.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0)]}

theorem rule32_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule32_nondegenerate.conditions rule32_nondegenerate.body
        rule32_nondegenerate.result rule32_nondegenerate.integrals := by
  refine L.reduction (derivative% rule32_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule32_nondegenerate, rule32, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d ^ 2 + b * c ^ 2 ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : (n + 1) * (b * c ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show (n + 1) * (b * c ^ 2 + a * d ^ 2) = (n + 1) * (a * d ^ 2 + b * c ^ 2) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : b * c ^ 2 + a * d ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, H7⟩, ⟨⟨hp1.1, hn3⟩, hn4⟩, ?_⟩
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : b * c ^ 2 + a * d ^ 2 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule32_nondegenerate_fractional_real : rule32_nondegenerate.HoldsF .real :=
    rule32_nondegenerate_reduction Laws.real .real

theorem rule32_nondegenerate_fractional_complex : rule32_nondegenerate.HoldsF .complex :=
    rule32_nondegenerate_reduction Laws.complex .complex

theorem rule37_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (-1) * 2 * (p + 1) := by linear_combination hq1
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := ((-1) * 2 * (p + 1)) + -1 * 1) (r := P.pow (c + d
      * x) ((-1) * 2 * (p + 1)) * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := ((-1) * 2 * (p + 1)) + -1
      * 1 + -1) (r := P.pow (c + d * x) ((-1) * 2 * (p + 1)) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := ((-1) * 2 * (p + 1)) + -1 * 2) (r := P.pow (c + d
      * x) ((-1) * 2 * (p + 1)) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => H3 (by linear_combination -2 * h)
  have hn2 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x) ((-1) * 2 * (p + 1)) = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_reduction Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_reduction Laws.complex

/-- `rule41` where the denominators of the result are not zero. -/
def rule41_nondegenerate : CRule := {rule41 with
  id := rule41.id ++ "_nondegenerate"
  conditions := rule41.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "d") (.int 2))
      (.var "a")) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "b"))) (.int 0), .ne (.app2 .add
      (.var "p") (.int 1)) (.int 0)]}

theorem rule41_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions rule41_nondegenerate.body
        rule41_nondegenerate.result rule41_nondegenerate.integrals := by
  refine L.reduction (derivative% rule41_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule41_nondegenerate, rule41, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : n = (-1) * 2 * p - 3 := by linear_combination hq1
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := ((-1) * 2 * p - 3) + 1) (r := P.pow (c + d
      * x) ((-1) * 2 * p - 3) * (c + d * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := ((-1) * 2 * p - 3) + 1 + -1) (r := P.pow (c + d
      * x) ((-1) * 2 * p - 3)) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * d ^ 2 + b * c ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : (((-1) * 2 * p - 3) + 1) * (b * c ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show (((-1) * 2 * p - 3) + 1) * (b * c ^ 2 + a * d ^ 2) = (-2) * (a * d ^ 2 + b * c ^ 2)
        * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H8)
  have hn3 : b * c ^ 2 + a * d ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨hp1.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : ((-1) * 2 * p - 3) + 1 ≠ 0 := by
    rw [show ((-1) * 2 * p - 3) + 1 = (-2) * (p + 1) by ring]
    exact mul_ne_zero (by norm_num) (H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x) ((-1) * 2 * p - 3) = X2 at *
  generalize eD1 : ((-1) * 2 * p - 3) + 1 = D1 at *
  generalize eD2 : b * c ^ 2 + a * d ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule41_nondegenerate_fractional_real : rule41_nondegenerate.HoldsF .real :=
    rule41_nondegenerate_reduction Laws.real

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF .complex :=
    rule41_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_2_7

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_2_7.rule40_fractional_complex : OSR.Rubi.S1_1_2_7.rule40.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_2_7.rule40_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_7.rule40, OSR.Rubi.S1_1_2_7.rule40_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_7.rule40_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_2_7.rule40_fractional_real : OSR.Rubi.S1_1_2_7.rule40.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_2_7.rule40_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_2_7.rule40, OSR.Rubi.S1_1_2_7.rule40_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_2_7.rule40_nondegenerate_fractional_real
