module

public import OSR.Calculus
public import OSR.Expr
public import OSR.HeadSemantics
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_9.Stated2
public import OSR.Rubi.C4.S4_7_9.Stated3
public import OSR.Rubi.C4.S4_7_9.Stated4
public import OSR.Toolkit.BracketMoves
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_9

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule33_v2fractional_real : CRule.HoldsFX rule33.heads rule33 .real :=
  ⟨by simp [Supported, rule33.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex :=
  ⟨by simp [Supported, rule33.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rule57_v2fractional_real : CRule.HoldsFX rule57.heads rule57 .real :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex :=
  ⟨by simp [Supported, rule57.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule58_v2fractional_real : CRule.HoldsFX rule58.heads rule58 .real :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex :=
  ⟨by simp [Supported, rule58.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule61_v2fractional_real : CRule.HoldsFX rule61.heads rule61 .real :=
  ⟨by simp [Supported, rule61.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex :=
  ⟨by simp [Supported, rule61.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule94_v2fractional_real : CRule.HoldsFX rule94.heads rule94 .real :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule94_v2fractional_complex : CRule.HoldsFX rule94.heads rule94 .complex :=
  ⟨by simp [Supported, rule94.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule95_v2fractional_real : CRule.HoldsFX rule95.heads rule95 .real :=
  ⟨by simp [Supported, rule95.heads], fun _ _ => mul_assoc_integral (by decide)⟩

theorem rule95_v2fractional_complex : CRule.HoldsFX rule95.heads rule95 .complex :=
  ⟨by simp [Supported, rule95.heads], fun _ _ => mul_assoc_integral (by decide)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule101_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule101.imaginaryVar "ι").conditions (rule101.imaginaryVar "ι").body (rule101.imaginaryVar "ι").result (rule101.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule101.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule101, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨⟨⟨H5, H6⟩, H5, H6⟩, ?_⟩
  refine eq_of_relation ((ι) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_relation ((-ι) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_relation (-I.sin (d * (a + b * I.ln (c * P.pow x n)) ^ 2)) hq1 ?_
  ring

theorem rule101_v2fractional_complex : CRule.HoldsFX rule101.heads rule101 .complex :=
  ⟨by simp [Supported, rule101.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule101.heads]) rule101 (by decide) (by decide)
      (rule101_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule102_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule102.imaginaryVar "ι").conditions (rule102.imaginaryVar "ι").body (rule102.imaginaryVar "ι").result (rule102.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule102.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule102, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H5, H6⟩ := hF
  refine ⟨⟨⟨H5, H6⟩, H5, H6⟩, ?_⟩
  refine eq_of_relation ((1) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_relation ((1) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  ring

theorem rule102_v2fractional_complex : CRule.HoldsFX rule102.heads rule102 .complex :=
  ⟨by simp [Supported, rule102.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule102.heads]) rule102 (by decide) (by decide)
      (rule102_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule103_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule103.imaginaryVar "ι").conditions (rule103.imaginaryVar "ι").body (rule103.imaginaryVar "ι").result (rule103.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule103.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule103, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H7, H8, H9⟩ := hF
  refine ⟨⟨⟨H7, H8, H9⟩, H7, H8, H9⟩, ?_⟩
  refine eq_of_relation ((P.pow (e * x) m * ι) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_relation ((-(P.pow (e * x) m * ι)) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_relation (-(P.pow (e * x) m * I.sin (d * (a + b * I.ln (c * P.pow x n)) ^ 2))) hq1 ?_
  ring

theorem rule103_v2fractional_complex : CRule.HoldsFX rule103.heads rule103 .complex :=
  ⟨by simp [Supported, rule103.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule103.heads]) rule103 (by decide) (by decide)
      (rule103_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule104_reduction [CharZero 𝕜] (L : Laws I P) (H : EulerLaws I) :
    AntiderivRecHoldsF I P "x" (rule104.imaginaryVar "ι").conditions (rule104.imaginaryVar "ι").body (rule104.imaginaryVar "ι").result (rule104.imaginaryVar "ι").integrals := by
  refine L.reduction (derivative% (rule104.imaginaryVar "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CRule.imaginaryVar, imaginaryVar, imaginaryCond, and_self, rule104, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨H7, H8, H9⟩ := hF
  refine ⟨⟨⟨H7, H8, H9⟩, H7, H8, H9⟩, ?_⟩
  refine eq_of_relation ((P.pow (e * x) m) / 2) (H.exp_neg hq1 (v := -1 * ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  refine eq_of_relation ((P.pow (e * x) m) / 2) (H.exp hq1 (v := ι * d * (a + b * I.ln (c * P.pow x n)) ^ 2) (u := d * (a + b * I.ln (c * P.pow x n)) ^ 2) (by ring)) ?_
  ring

theorem rule104_v2fractional_complex : CRule.HoldsFX rule104.heads rule104 .complex :=
  ⟨by simp [Supported, rule104.heads, Heads.imaginaryUnit], fun E hE =>
    antiderivRecHoldsF_imaginary_complex (z := "ι") hE (by simp [rule104.heads]) rule104 (by decide) (by decide)
      (rule104_reduction (Laws.complexWith E) (EulerLaws.complexWith E))⟩

end

end OSR.Rubi.S4_7_9
