module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_1_3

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR.Lp47AlgebraWeighted (WeightedStep weightedEnv single scaled)
open OSR.Lp49AlgebraKernels (split_quadratic sumlaw)
open OSR.Lp48AlgebraKernels (proportional)

omit [CharZero 𝕜] in
theorem rubi1213r144_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule81.conditions rule81.body
      rule81.result rule81.integrals := by
  intro env _ t source
  simpa [rule81, DefinedF, evalF, recEnv] using source

theorem rule81_fractional_real : rule81.HoldsF .real :=
  rubi1213r144_holdsF Interp.real PowerExt.real

theorem rule81_fractional_complex : rule81.HoldsF .complex :=
  rubi1213r144_holdsF Interp.complex PowerExt.complex

end

end OSR.Rubi.S1_2_1_3

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_1_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule83_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule83.conditions rule83.body rule83.result rule83.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule83, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, -, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = (-(k1 : 𝕜) - (k2 : 𝕜) - 1) / 2 := by linear_combination (1 / 2) * hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2]
  refine ⟨⟨H8, hp1.1, hp2.1⟩, ?_⟩
  ring

theorem rule83_fractional_real : rule83.HoldsF .real := rule83_linear Laws.real

theorem rule83_fractional_complex : rule83.HoldsF .complex := rule83_linear Laws.complex

theorem rule92_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule92.conditions rule92.body rule92.result rule92.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule92, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨hp1.1, H8⟩, H7, H8⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  field_simp
  ring

theorem rule92_fractional_real : rule92.HoldsF .real := rule92_linear Laws.real

theorem rule92_fractional_complex : rule92.HoldsF .complex := rule92_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule79` where the denominators of the result are not zero. -/
def rule79_nondegenerate : CRule := {rule79 with
  id := rule79.id ++ "_nondegenerate"
  conditions := rule79.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul
      (.var "b") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "d")) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.var "c")) (.var "e")) (.var "f"))) (.int 0)]}

theorem rule79_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule79_nondegenerate.conditions rule79_nondegenerate.body
        rule79_nondegenerate.result rule79_nondegenerate.integrals := by
  refine L.reduction (derivative% rule79_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule79_nondegenerate, rule79, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * (d + e * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * e * g - c * d * g - c * e * f ≠ 0 := fun h => H8 (by linear_combination h)
  have hn4 : g * (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) ≠ 0 := by
    rw [show g * (n + 1) * (c * e * f + c * d * g + -1 * b * e * g) = (-1) * (n + 1) * g * (b * e
        * g - c * d * g - c * e * f) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H4)) (hn3)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H11⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn5 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn6 : c * e * f + c * d * g + -1 * b * e * g ≠ 0 := fun h => hn3 (by linear_combination -h)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : c * e * f + c * d * g + -1 * b * e * g = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule79_nondegenerate_fractional_real : rule79_nondegenerate.HoldsF .real :=
    rule79_nondegenerate_reduction Laws.real .real

theorem rule79_nondegenerate_fractional_complex : rule79_nondegenerate.HoldsF .complex :=
    rule79_nondegenerate_reduction Laws.complex .complex

/-- `rule80` where the denominators of the result are not zero. -/
def rule80_nondegenerate : CRule := {rule80 with
  id := rule80.id ++ "_nondegenerate"
  conditions := rule80.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n"))
      (.app2 .mul (.int 2) (.var "p"))) (.int 4)) (.int 0)]}

theorem rule80_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule80_nondegenerate.conditions rule80_nondegenerate.body
        rule80_nondegenerate.result rule80_nondegenerate.integrals := by
  refine L.reduction (derivative% rule80_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule80_nondegenerate, rule80, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, -, ⟨k1, hi1⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : m = (2 - (k1 : 𝕜)) / 2 := by linear_combination hq2
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 2) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := n + 1) (r := P.pow (f + g * x) n * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2) * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1
      * 2 + -1) (r := P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f + g * x) (e := n + 1 + -1) (r := P.pow (f + g * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := d + e * x) (e := ((2 - (k1 : 𝕜)) / 2) + -1 * 1) (r := P.pow (d + e
      * x) ((2 - (k1 : 𝕜)) / 2) * (d + e * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : 2 * n + (k1 : 𝕜) + 4 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : c * g * (n + (k1 : 𝕜) / 2 + 2) ≠ 0 := by
    rw [show c * g * (n + (k1 : 𝕜) / 2 + 2) = (1 / 2) * c * g * (2
        * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H4)) (hn2)
  refine ⟨⟨⟨hp7.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : n + (k1 : 𝕜) / 2 + 2 ≠ 0 := by
    rw [show n + (k1 : 𝕜) / 2 + 2 = (1 / 2) * (2 * n + (k1 : 𝕜) + 4) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize P.pow (f + g * x) n = X2 at *
  generalize P.pow (d + e * x) ((2 - (k1 : 𝕜)) / 2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : n + (k1 : 𝕜) / 2 + 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule80_nondegenerate_fractional_real : rule80_nondegenerate.HoldsF .real :=
    rule80_nondegenerate_reduction Laws.real

theorem rule80_nondegenerate_fractional_complex : rule80_nondegenerate.HoldsF .complex :=
    rule80_nondegenerate_reduction Laws.complex

theorem rule85_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule85.conditions rule85.body rule85.result rule85.integrals := by
  refine L.reduction (derivative% rule85) rfl (by decide) fun env hc x hF => ?_
  simp only [rule85, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H5)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e
      * x)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (d + e * x) ^ (k1 - 1) = (d + e * x) ^ k1 * (d + e * x)⁻¹ := hz1
  have hp3 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1) (r := P.pow (d + e * x) m
      * ((d + e * x) ^ k1 * (d + e * x)⁻¹)) 1 (k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p * (d
      * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹ := hz3
  have hp7 := L.shift (v := d + e * x) (e := m + (k1 : 𝕜) + -1 * 1 + -1) (r := P.pow (d + e
      * x) m * ((d + e * x) ^ k1 * ((d + e * x) ^ 2)⁻¹)) 1 (k1 - 2) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := p + 1 + -1) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  have hp10 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1
      * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  refine ⟨⟨⟨H9, H11⟩, ⟨⟨hp6.1, hp1.1⟩, hp2.1, hp9.1⟩, hp2.1, hp10.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H7) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero (H2))))
          (H1)⟩, hp6.1, mul_ne_zero (mul_ne_zero (H7) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule85_fractional_real : rule85.HoldsF .real := rule85_reduction Laws.real

theorem rule85_fractional_complex : rule85.HoldsF .complex := rule85_reduction Laws.complex

theorem rule90_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule90.conditions rule90.body rule90.result rule90.integrals := by
  refine L.reduction (derivative% rule90) rfl (by decide) fun env hc x hF => ?_
  simp only [rule90, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.int_pow (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.int_pow (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : (d + e * x) ^ (k1 + k2 - 1) = (d + e * x) ^ k1 * (d + e * x) ^ k2 * (d + e
      * x)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1) (r := (d + e
      * x) ^ k1 * (d + e * x) ^ k2 * (d + e * x)⁻¹) (k1 + k2 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : e ^ (k1 - 1) = e ^ k1
      * e⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := e) (e := (k1 : 𝕜) + -1 * 1) (r := e ^ k1 * e⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hp7 := L.int_pow (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz3 : (d + e * x) ^ (k1 + k2 - 2) = (d + e * x) ^ k1 * (d + e * x) ^ k2 * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift₂ (m := k1) (n := k2) (L.pow.ne_zero _ _ H8) 1 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := d + e * x) (e := (k2 : 𝕜) + (k1 : 𝕜) + -1 * 1 + -1) (r := (d + e
      * x) ^ k1 * (d + e * x) ^ k2 * ((d + e * x) ^ 2)⁻¹) (k1 + k2 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hp9 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  have hz4 : (d + e * x) ^ (k1 - 2) = (d + e * x) ^ k1 * ((d + e
      * x) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := d + e * x) (e := (k1 : 𝕜) + -1 * 2) (r := (d + e * x) ^ k1
      * ((d + e * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨⟨hp7.1, hp2.1⟩, hp3.1, hp10.1⟩, hp3.1, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩,
      hp5.1⟩, hp6.1, mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H2)) (inv_ne_zero
          (H2)))) (H1)⟩, hp7.1, mul_ne_zero (mul_ne_zero (H6) ((zpow_ne_zero k1 H2))) (H1)⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize g ^ k1 = X4 at *
  generalize (d + e * x) ^ k1 = X5 at *
  generalize e ^ k1 = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + (k1 : 𝕜) + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule90_fractional_real : rule90.HoldsF .real := rule90_reduction Laws.real

theorem rule90_fractional_complex : rule90.HoldsF .complex := rule90_reduction Laws.complex

theorem rule101_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule101.conditions rule101.body rule101.result rule101.integrals :=
        by
  refine L.reduction (derivative% rule101) rfl (by decide) fun env hc x hF => ?_
  simp only [rule101, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 2 + -1) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := (k1 : 𝕜) / 2 + -1 * 3) (r := P.pow (d + e
      * x) ((k1 : 𝕜) / 2) * ((d + e * x) ^ 3)⁻¹) 1 (-3) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) - 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 3
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (1) * h0)) (fun Ho1' =>
      (by norm_num : (3 : 𝕜) ≠ 0) (by linear_combination h0 - (2) * Ho1'))
  have hn2 : c * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) ≠ 0 := by
    rw [show c * g * (2 * ((k1 : 𝕜) / 2) + -1 * 1) = ((k1 : 𝕜) - 1) * c * g by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (hn1) (H4)) (H2)
  have hn3 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn4 := L.of_root_ne H6 hn3
  have hn5 : f + g * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * x + c
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (f + g * x) 2 * h)
  have hn7 := L.of_root_ne H7 hn6
  have hn8 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨hp3.1, ⟨H6, H7⟩, H8⟩, ⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, hn2⟩, hn2⟩, fun _ => hn5, fun _ => hn8⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn9 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  generalize P.pow (d + e * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) - c * x ^ 2 + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : (-(g * x) + X2 ^ 2) + g * x = D2 at *
  generalize eD3 : (-(b * x) - c * x ^ 2 + X3 ^ 2) + b * x + c * x ^ 2 = D3 at *
  generalize eD4 : 2 * ((k1 : 𝕜) / 2) + -1 * 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rule101_fractional_real : rule101.HoldsF .real := rule101_reduction Laws.real .real

theorem rule101_fractional_complex : rule101.HoldsF .complex :=
    rule101_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_1_3
