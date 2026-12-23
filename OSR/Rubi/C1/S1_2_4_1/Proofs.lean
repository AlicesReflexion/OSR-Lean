module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_4_1.Stated
public import OSR.Rule
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_1

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem improperTrinomEq_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule1.conditions listRule1.body listRule1.result listRule1.integrals := by
  intro env hc t hF
  have hq : env "q" = env "n" := by
    have h := (hc (.eq (.var "n") (.var "q")) (by simp [listRule1])).2.2
    simp only [eval] at h
    exact h.symm
  have hr : env "r" = env "n" := by
    have h := (hc (.eq (.var "r") (.var "n")) (by simp [listRule1])).2.2
    simpa only [eval] using h
  have hsum : ∀ w : 𝕜, ∀ k : ℤ, env "a" * w ^ k + env "b" * w ^ k + env "c" * w ^ k =
      (env "a" + env "b" + env "c") * w ^ k := fun w k => by ring
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1, Defined, eval, hq, hr, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule1, Defined, eval, hq, hr, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule1, Defined, eval, hq, hr, hkn, hkp, hsum] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [listRule1, Defined]
  · simp only [listRule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (listRule1.integrals.map (·.1)) Φ "x" w)
        listRule1.result) = Φ "I1" := by
      funext w
      simp [listRule1, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [listRule1, eval, hq, hr, hkn, hkp, hsum]

theorem listRule1_real : listRule1.Holds .real := improperTrinomEq_holds Interp.real

theorem listRule1_complex : listRule1.Holds .complex := improperTrinomEq_holds Interp.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule10_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule10.x rule10.conditions rule10.body rule10.result
      rule10.integrals rule10.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .pow (.app2 _ (.app2 _ (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by
    decide))) (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide)))) (.app2 _ (.var rfl)
    (.pow .linear_self (.of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp
    [DefinedF]) (by simp [evalF, show rule10.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide)

theorem rule10_fractional_real : CRule.HoldsF rule10 .real :=
  rule10_substF PowerCalc.real PowerAlg.real

theorem rule10_fractional_complex : CRule.HoldsF rule10 .complex :=
  rule10_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_4_1

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_4_1

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule2_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule2, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * q) (r := P.pow x q ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift₂ (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H9 H8
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift₂ (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) 1 (-1) 0 H10 H8
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.int_pow (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q) = (P.pow x (2
          * n + -1 * q) * c + P.pow x n * b + P.pow x q * a) by ring, ])
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H8)
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
        * (P.pow x q)⁻¹) = ((P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
        * a)) / (P.pow x q) by (generalize P.pow x (2 * n + -1 * q) = X3 at *; generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n
      * b + P.pow x q * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
          * (P.pow x q)⁻¹) = (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x (2 * n + -1 * q) = X3 at *; generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (2 * n + -1 * q) = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (X3 * c + X2 * b + X1 * a) ^ k1 = X5 at *
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

theorem rule9_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  exact ⟨⟨⟨⟨H8, H9⟩, H10⟩, H11⟩, rfl⟩

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_linear Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, Hg1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := 2 * n + -1 * q + -1) (r := P.pow x (2 * n + -1 * q)
      * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) p * (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x (2
      * n + -1 * q)) p * (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨H9, hp4.1⟩, ⟨⟨H9, H10⟩, H11⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H9, H10⟩, H11⟩, H12⟩, H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (2 * n + -1 * q) = X3 at *
  generalize P.pow (a * X1 + b * X2 + c * X3) p = X4 at *
  generalize eD1 : a * X1 + b * X2 + c * X3 = D1 at *
  generalize eD2 : p * (2 * n + -1 * q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_reduction Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem listRule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" listRule1.conditions listRule1.body listRule1.result
        listRule1.integrals := by
  refine L.reduction (derivative% listRule1) rfl (by decide) fun env hc x hF => ?_
  simp only [listRule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Smooth] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := (a + b + c) * P.pow x r) (e := p) (r := P.pow
      (a * P.pow x r + b * P.pow x r + c * P.pow x r) p) 1 0 H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H1, hp1.1⟩

theorem listRule1_fractional_real : listRule1.HoldsF .real := listRule1_reduction Laws.real

theorem listRule1_fractional_complex : listRule1.HoldsF .complex := listRule1_reduction Laws.complex

end

end OSR.Rubi.S1_2_4_1
