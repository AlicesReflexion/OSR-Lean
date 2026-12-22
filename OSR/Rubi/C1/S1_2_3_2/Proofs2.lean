module

public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSuccSubstitution
public import OSR.Toolkit.ReductionFormula
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_2

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule6_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P listRule6.x listRule6.conditions listRule6.body listRule6.result
      listRule6.integrals listRule6.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var rfl)
    (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem listRule6_fractional_real : CRule.HoldsF listRule6 .real :=
  listRule6_substF PowerCalc.real PowerAlg.real

theorem listRule6_fractional_complex : CRule.HoldsF listRule6 .complex :=
  listRule6_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule41_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule41.x rule41.conditions rule41.body rule41.result
      rule41.integrals rule41.substs :=
  antiderivSubstHoldsF_affine_pow K "v0" "v1" "m" (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (fun _ hc => hc _ (List.mem_of_getElem? (i := 1) rfl))
    fun env hc hb v => .mul_right (.var_pow K hb (hc _ (List.mem_of_getElem? (i := 1) rfl))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide))))
    (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by
    decide) rfl (by simp [DefinedF]) (by simp [evalF, show rule41.x = "x" from rfl])) (by
    decide)))) (.var rfl) (by decide))

theorem rule41_fractional_real : CRule.HoldsF rule41 .real :=
  rule41_substF PowerCalc.real PowerAlg.real

theorem rule41_fractional_complex : CRule.HoldsF rule41 .complex :=
  rule41_substF PowerCalc.complex PowerAlg.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule32_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule32.x rule32.conditions rule32.body rule32.result
      rule32.integrals rule32.substs :=
  antiderivSubstHoldsF_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .factor_mul (fun _ => eval_power_self) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_over K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.app2 _ (.var rfl) (.power_over K A hv (K.succ_two (K.int_over_succ (hc
    _ (List.mem_of_getElem? (i := 2) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.eval_two (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rule32_fractional_real : CRule.HoldsF rule32 .real :=
  rule32_substF PowerCalc.real PowerAlg.real

theorem rule32_fractional_complex : CRule.HoldsF rule32 .complex :=
  rule32_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_3_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule37_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n,
      env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + -1 * n * (k1 : 𝕜)) (r := P.pow x m * P.pow x (-1
      * n) ^ k1) 1 k1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H9 ⊢
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H7)
  have hn1 : P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c) * (1 / P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X2 at *; field_simp; ring), h, zero_mul])
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.int_pow (v := a + b * P.pow x (-1 * n) + c * (P.pow x (-1
      * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n) * a + c) ^ k1
      * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * P.pow x (-1 * n) + c * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) ^ 2
          * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp; ring), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = ((P.pow x (-1 * n) ^ 2
        * b + P.pow x (-1 * n) * a + c)) / (P.pow x (-1
        * n) ^ 2) by (generalize P.pow x (-1 * n) = X2 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H7))
  have hz2 : P.pow x (-1 * n) ^ (-(2 * k1)) = ((P.pow x (-1
      * n) ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1
      * n) ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n) ^ 2 * b + P.pow x (-1 * n)
      * a + c) ^ k1 * ((P.pow x (-1 * n) ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show b + a * (P.pow x (-1 * n))⁻¹ + c * (P.pow x (-1 * n) ^ 2)⁻¹ = (P.pow x (-1
          * n) ^ 2 * b + P.pow x (-1 * n) * a + c) * P.pow x (-1
          * n) ^ (-2 : ℤ) by (generalize P.pow x (-1 * n) = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp2.1, ⟨hp1.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x m = X1 at *
  generalize P.pow x (-1 * n) = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 ^ 2 * b + X2 * a + c) ^ k1 = X4 at *
  field_simp

theorem rule37_fractional_real : rule37.HoldsF .real := rule37_linear Laws.real

theorem rule37_fractional_complex : rule37.HoldsF .complex := rule37_linear Laws.complex

/-- RUBI 1.2.3.2 #39, with b^2 - 4 a c ≥ 0. -/
def rule34_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r39_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202727
  description := "RUBI 1.2.3.2 #39"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:39" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#39"

theorem rule34_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule34_nondegenerate.conditions rule34_nondegenerate.body rule34_nondegenerate.result rule34_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule34_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, Hg1⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H11 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨H8, ⟨(L.root_of_nonneg _ Hg1), H9⟩, hn4⟩, H8, ⟨(L.root_of_nonneg _ Hg1), H9⟩, hn6⟩,
      ⟨⟨(L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩,
      (L.root_of_nonneg _ Hg1), (L.root_ne (L.root_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg1)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X2 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule34_nondegenerate_fractional_real : rule34_nondegenerate.HoldsF .real := rule34_nondegenerate_linear Laws.real

theorem rule34_nondegenerate_fractional_complex : rule34_nondegenerate.HoldsF .complex := rule34_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule35_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule35.conditions rule35.body rule35.result rule35.integrals := by
  refine L.reduction (derivative% rule35) rfl (by decide) fun env hc x hF => ?_
  simp only [rule35, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n
      * b + a)⁻¹ := zpow_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  have hp7 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hp8 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * d * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * d * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * d * n
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2))
        (H6)) (hn2)) (hn3)
  have hn5 : a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (k1 : 𝕜) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H6)) (hn2)) (hn3)
  refine ⟨⟨⟨H9, ⟨H10, hp1.1⟩, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10⟩, ⟨H10, hp1.1⟩, hp7.1⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule35_fractional_real : rule35.HoldsF .real := rule35_reduction Laws.real .real

theorem rule35_fractional_complex : rule35.HoldsF .complex := rule35_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_3_2
