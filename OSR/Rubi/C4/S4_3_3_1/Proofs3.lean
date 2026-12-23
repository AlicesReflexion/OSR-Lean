module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C4.S4_3_3_1.Stated2
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_3_3_1

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" (rule17.imaginaryVar "ι").conditions (rule17.imaginaryVar "ι").body (rule17.imaginaryVar "ι").result (rule17.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule17.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  refine ⟨⟨⟨⟨⟨H12, H9⟩, H12, H11⟩, H12⟩, ⟨⟨H12, H9⟩, H12, H11⟩, H12⟩, ?_⟩
  refine eq_of_relation (-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * I.tan (e + f * x))) hq1 ?_
  ring

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule17.heads]) rule17 (by decide) (by decide)
      (rule17_reduction (Laws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule32_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" (rule32.imaginaryVar "ι").conditions (rule32.imaginaryVar "ι").body (rule32.imaginaryVar "ι").result (rule32.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule32.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule32, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨⟨⟨H10, H11⟩, H12, H13⟩, H14⟩ := hF
  refine ⟨⟨⟨⟨⟨H14, H11⟩, H14, H13⟩, H14⟩, ⟨⟨H14, H11⟩, H14, H13⟩, H14⟩, ?_⟩
  refine eq_of_relation (-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan (e + f * x)) n * B * I.tan (e + f * x))) hq1 ?_
  ring

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule32.heads]) rule32 (by decide) (by decide)
      (rule32_reduction (Laws.complexWith E))⟩

end

end OSR.Rubi.S4_3_3_1
