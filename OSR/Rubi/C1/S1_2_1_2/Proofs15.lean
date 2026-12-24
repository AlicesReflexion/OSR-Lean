module

public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutResult
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.ConstantFactor
public import OSR.Toolkit.FactorReduction
public import OSR.Toolkit.General
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.RealRule
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.2.1.2 that are refuted as RUBI prints them. -/

namespace OSR.Rubi.S1_2_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule19` with a change: the condition c (b² - 4 a c) < 0. Without it: over ℝ the result contains
√(-c (a + b x + c x²)/(b² - 4 a c)), which has a value where √(a + b x + c x²) is not 0 only if c
(b² - 4 a c) is negative. -/
def rule19_nondegenerate : CRule := {rule19 with
  id := rule19.id ++ "_nondegenerate"
  conditions := [.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))]}

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real := by
  have key : ∀ a b c x : ℝ, c * (b ^ 2 + -1 * 4 * a * c) < 0 →
      0 < -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ∧
      -1 * c * (a + b * x + c * x ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
        -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2) ∧
      -1 * a * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ + -1 * b * c * x * (b ^ 2 + -1 * 4 * a * c)⁻¹ +
        -1 * c ^ 2 * x ^ 2 * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
        -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2) := by
    intro a b c x h
    refine ⟨?_, by ring, by ring⟩
    have h0 : b ^ 2 + -1 * 4 * a * c ≠ 0 := right_ne_zero_of_mul h.ne
    have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
        -(c * (b ^ 2 + -1 * 4 * a * c)) * ((b ^ 2 + -1 * 4 * a * c)⁻¹) ^ 2 := by field_simp
    rw [this]
    have := inv_ne_zero h0
    have h2 : 0 < -(c * (b ^ 2 + -1 * 4 * a * c)) := by linarith
    positivity
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule19_nondegenerate, rule19,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
    simp only [real_root_two, real_rootDefined_two, real_lt, true_and, and_true] at hc hF ⊢
    obtain ⟨k1, k2, k3⟩ := key a b c x hc
    have hQ := arg_pos_of_sqrt_ne hF.2.2
    obtain ⟨s1, s2, s3⟩ := sqrt_mul_ratio k1 hQ
    rw [k2, k3]
    have hD : ¬b ^ 2 + -1 * 4 * a * c = 0 := right_ne_zero_of_mul hc.ne
    have s2' : ¬√(-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2)) = 0 := s2
    refine ⟨by tauto, by tauto, ?_⟩
    have hQ0 := hF.2.2
    generalize √(-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2)) = s at *
    generalize √(a + b * x + c * x ^ 2) = q at *
    field_simp
  · simp only [rule19_nondegenerate, rule19,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
    simp only [real_root_two, real_rootDefined_two, real_lt, true_and, and_true] at hc hF hG ⊢
    obtain ⟨k1, k2, -⟩ := key a b c x hc
    obtain ⟨-, l2, -⟩ := key a b c y hc
    rw [k2, l2, (sqrt_mul_ratio k1 (arg_pos_of_sqrt_ne hF.2.2)).1,
      (sqrt_mul_ratio k1 (arg_pos_of_sqrt_ne hG.2.2)).1]

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `listRule64` with a change: the condition c (b² - 4 a c) < 0. Without it: over ℝ the result
contains √(-c (a + b x + c x²)/(b² - 4 a c)), which has a value where √(a + b x + c x²) is not 0
only if c (b² - 4 a c) is negative. -/
def listRule64_nondegenerate : CRule := {listRule64 with
  id := listRule64.id ++ "_nondegenerate"
  conditions := [.gt (.int 0) (.app2 .mul (.var "c") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))))]}

theorem listRule64_nondegenerate_fractional_real : listRule64_nondegenerate.HoldsF .real := by
  have key : ∀ a b c x : ℝ, c * (b ^ 2 + -1 * 4 * a * c) < 0 →
      0 < -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ ∧
      -1 * c * (a + b * x + c * x ^ 2) * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
        -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2) ∧
      -1 * a * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ + -1 * b * c * x * (b ^ 2 + -1 * 4 * a * c)⁻¹ +
        -1 * c ^ 2 * x ^ 2 * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
        -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2) := by
    intro a b c x h
    refine ⟨?_, by ring, by ring⟩
    have h0 : b ^ 2 + -1 * 4 * a * c ≠ 0 := right_ne_zero_of_mul h.ne
    have : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ =
        -(c * (b ^ 2 + -1 * 4 * a * c)) * ((b ^ 2 + -1 * 4 * a * c)⁻¹) ^ 2 := by field_simp
    rw [this]
    have := inv_ne_zero h0
    have h2 : 0 < -(c * (b ^ 2 + -1 * 4 * a * c)) := by linarith
    positivity
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [listRule64_nondegenerate, listRule64,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
    simp only [real_root_two, real_rootDefined_two, real_lt, true_and, and_true] at hc hF ⊢
    obtain ⟨k1, k2, k3⟩ := key a b c x hc
    have hQ := arg_pos_of_sqrt_ne hF.2.2
    obtain ⟨s1, s2, s3⟩ := sqrt_mul_ratio k1 hQ
    rw [k2, k3]
    have hD : ¬b ^ 2 + -1 * 4 * a * c = 0 := right_ne_zero_of_mul hc.ne
    have s2' : ¬√(-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2)) = 0 := s2
    refine ⟨by tauto, by tauto, ?_⟩
    have hQ0 := hF.2.2
    generalize √(-1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ * (a + b * x + c * x ^ 2)) = s at *
    generalize √(a + b * x + c * x ^ 2) = q at *
    field_simp
  · simp only [listRule64_nondegenerate, listRule64,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
    simp only [real_root_two, real_rootDefined_two, real_lt, true_and, and_true] at hc hF hG ⊢
    obtain ⟨k1, k2, -⟩ := key a b c x hc
    obtain ⟨-, l2, -⟩ := key a b c y hc
    rw [k2, l2, (sqrt_mul_ratio k1 (arg_pos_of_sqrt_ne hF.2.2)).1,
      (sqrt_mul_ratio k1 (arg_pos_of_sqrt_ne hG.2.2)).1]

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule79` with a change: the condition e > 0; the test m² = 1/4 is not needed. Without it: over ℝ
the integrand can have a value for e < 0 if m is an integer, or on the side where x is negative, but
x^m, or the quotient (e x)^m/x^m, then has no value there or is not a constant. -/
def rule79_nondegenerate : CRule := {rule79 with
  id := rule79.id ++ "_nondegenerate"
  conditions := [.gt (.var "e") (.int 0)]}

theorem rule79_nondegenerate_fractional_real : rule79_nondegenerate.HoldsF .real := by
  refine Laws.real.reduction_const (by decide) (fun env hc x hF => ?_)
    (fun env hc x y hF hG => ?_)
  · simp only [rule79_nondegenerate, rule79,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m at *
    simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_lt] at hc hF ⊢
    obtain ⟨h1, h2, h3⟩ := rpow_mul_pos_left hc hF.1
    refine ⟨⟨h1, hF.2⟩, ⟨hF.1, h1, h3⟩, ?_⟩
    field_simp
  · simp only [rule79_nondegenerate, rule79,
      List.cons_append, List.nil_append,     Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil] at hc hF hG ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "m" = m at *
    simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, real_lt] at hc hF hG ⊢
    obtain ⟨-, h2, h3⟩ := rpow_mul_pos_left hc hF.1
    obtain ⟨-, l2, l3⟩ := rpow_mul_pos_left hc hG.1
    rw [h2, l2, mul_inv_cancel_right₀ h3, mul_inv_cancel_right₀ l3]

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
/-- `rule79` with a change: only points x are taken where x is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of the
power x^m, although the integrand is differentiable there. -/
def rule79_offCut : CRule := {rule79 with
  id := rule79.id ++ "_off_cut"
  conditions := [.eq (.pow (.var "m") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1))))]
  offCutComplex := [(.var "x")]}

/-- The heads `rule79_offCut` uses, with their registered meanings. -/
def rule79_offCut.heads : List OSR.HeadSem := []

theorem rule79_offCut_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule79_offCut.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.var "x") (.var "m"))) rule79_offCut.body)
      rule79_offCut.result rule79_offCut.integrals := by
  refine L.reduction_factor (derivative% (Laws.factorRule rule79_offCut)) rfl (by decide) fun env hc x hF _ => ?_
  simp only [rule79_offCut, rule79, List.cons_append, List.nil_append, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have hq1 := hc
  obtain ⟨H1, H2, H3, H4⟩ := hF
  have hn1 := L.of_root_ne H3 H4
  have hp1 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨H1, H3, H4⟩, ⟨H2, H1, (L.pow_ne H1)⟩, fun ψ => ?_⟩
  have hx1 : P.pow x m ≠ 0 := (L.pow_ne H1)
  have hn2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination x * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize P.pow x m = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  field_simp
  ring

theorem rule79_offCut_v2fractional_complex : CRule.HoldsFX rule79_offCut.heads rule79_offCut .complex :=
  holdsFX_offCut_result_rec (by decide) (by simp [Supported, rule79_offCut.heads])
    (fun _ _ => cutThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := AntiderivRecHoldsF.of_added (rule79_offCut_reduction (.offLog E)) hc hF (he.mono fun v hv => by
        exact ⟨by simp [DefinedF], by simp [DefinedF], .inr (.inl (hv _ (by simp [rule79_offCut])))⟩)
      exact h1

end

end OSR.Rubi.S1_2_1_2
