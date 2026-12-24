module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_1_10.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_10

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2, Ho3, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.int_pow (v := I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := I.sin (e + f * x) ^ k1) k1
      (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hp2 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hz1 : I.sin (e + f * x) ^ (k1 - 1) = I.sin (e + f * x) ^ k1 * (I.sin (e + f * x))⁻¹ :=
      zpow_shift (n := k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.int_pow (v := I.sin (e + f * x)) (e := (k1 : 𝕜) + -1) (r := I.sin
      (e + f * x) ^ k1 * (I.sin (e + f * x))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp5 := L.int_pow (v := I.sin (e + f * x)) (e := (k1 : 𝕜) + -1 * 1) (r := I.sin
      (e + f * x) ^ k1 * (I.sin (e + f * x))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho3 Ho3
      (by push_cast; linear_combination -h)
  have hn2 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp2.1, hp5.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * x) m = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_reduction Laws.real .real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule13.imaginaryVar "ι").conditions (rule13.imaginaryVar "ι").body (rule13.imaginaryVar "ι").result (rule13.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule13.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule13, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  refine ⟨by tauto, ?_⟩
  refine eq_of_relation ((P.pow (c + d * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * ι * (e + f * x)) (u := e + f * x) (by ring)) ?_
  refine eq_of_relation ((-(P.pow (c + d * x) m * ι)) / 2) (H.exp hq1 (v := ι * (e + f * x)) (u := e + f * x) (by ring)) ?_
  refine eq_of_relation (-(P.pow (c + d * x) m * I.sin (e + f * x))) hq1 ?_
  ring

theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  ⟨by simp [Supported, rule13.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule13.heads]) rule13 (by decide) (by decide)
      (rule13_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

end OSR.Rubi.S4_1_10
