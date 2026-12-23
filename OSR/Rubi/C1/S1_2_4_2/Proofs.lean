module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_4_2.Stated
public import OSR.Rule
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_4_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem monoImproperTrinomEq_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  intro env hc t hF
  have hq : env "q" = env "n" := by
    have h := (hc (.eq (.var "q") (.var "n")) (by simp [rule1])).2.2
    simp only [eval] at h
    exact h
  have hr : env "r" = env "n" := by
    have h := (hc (.eq (.var "r") (.var "n")) (by simp [rule1])).2.2
    simpa only [eval] using h
  have hsum : ∀ w : 𝕜, ∀ k : ℤ, env "a" * w ^ k + env "b" * w ^ k + env "c" * w ^ k =
      (env "a" + env "b" + env "c") * w ^ k := fun w k => by ring
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, hq, hr, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, hq, hr, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, hq, hr, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule1, Defined, eval, hq, hr, hkm, hkn, hkp, hsum] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [rule1, Defined]
  · simp only [rule1, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule1.integrals.map (·.1)) Φ "x" w)
        rule1.result) = Φ "I1" := by
      funext w
      simp [rule1, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule1, eval, hq, hr, hkm, hkn, hkp, hsum]

theorem rule1_real : rule1.Holds .real := monoImproperTrinomEq_holds Interp.real

theorem rule1_complex : rule1.Holds .complex := monoImproperTrinomEq_holds Interp.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule21_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule21.x rule21.conditions rule21.body rule21.result
      rule21.integrals rule21.substs :=
  antiderivSubstHoldsF_affine K "u0" "u1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow .linear_self (.var rfl) (by decide)) (.pow (.app2 _ (.app2 _
    (.app2 _ (.var rfl) (.pow .linear_self (.var rfl) (by decide))) (.app2 _ (.var rfl) (.pow
    .linear_self (.var rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .linear_self (.of_eq (hc _
    (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedF]) (by simp [evalF, show
    rule21.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide))

theorem rule21_fractional_real : CRule.HoldsF rule21 .real :=
  rule21_substF PowerCalc.real PowerAlg.real

theorem rule21_fractional_complex : CRule.HoldsF rule21 .complex :=
  rule21_substF PowerCalc.complex PowerAlg.complex

end

end OSR.Rubi.S1_2_4_2

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_4_2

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
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.shift₂ (v := x) (e := m + (k1 : 𝕜) * q) (r := P.pow x m
      * P.pow x q ^ k1) 1 k1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift₂ (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H11 H10
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift₂ (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) 1 (-1) 0 H12 H10
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp4 := L.int_pow (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q) = (P.pow x (2
          * n + -1 * q) * c + P.pow x n * b + P.pow x q * a) by ring, ])
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H10)
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
        * (P.pow x q)⁻¹) = ((P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
        * a)) / (P.pow x q) by (generalize P.pow x (2 * n + -1 * q) = X4 at *; generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H10))
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n
      * b + P.pow x q * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
          * (P.pow x q)⁻¹) = (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x (2 * n + -1 * q) = X4 at *; generalize P.pow x n = X3 at *; generalize P.pow x q = X2 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H10))
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x n = X3 at *
  generalize P.pow x (2 * n + -1 * q) = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize (X4 * c + X3 * b + X2 * a) ^ k1 = X6 at *
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real := rule2_linear Laws.real

theorem rule2_fractional_complex : rule2.HoldsF .complex := rule2_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule9_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H11 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp3 := L.shift₂ (v := x) (e := m + -1 * (k1 : 𝕜) + q + 1) (r := P.pow x m * P.pow x q
      * ((x ^ k1)⁻¹ * x)) 1 1 (1 - k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H11 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift₂ (v := x) (e := m + -1 * (k1 : 𝕜) + q + 1 + -1) (r := P.pow x m * P.pow x q
      * (x ^ k1)⁻¹) 1 1 (-k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz4
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb6 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H11 rfl
      (by push_cast; ring) (by rw [hb6]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift₂ (v := x) (e := m + -1 * ((k1 : 𝕜) + -1 * 2 * q)) (r := P.pow x m
      * P.pow x q ^ 2 * (x ^ k1)⁻¹) 1 2 (-k1) H10 H11
      rfl (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H14 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp11.2, hp12.2]
  refine ⟨⟨⟨hp10.1, hp4.1⟩, ⟨⟨H11, hp1.1⟩, hp2.1⟩, hp12.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H11, hp1.1⟩,
      hp2.1⟩, H14⟩, mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩,
      mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H11)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * (2 * (k1 : 𝕜) + -1 * q) + 1 = D2 at *
  generalize eD3 : m + p * q + ((k1 : 𝕜) + -1 * q) * (2 * p + -1 * 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule9_fractional_real : rule9.HoldsF .real := rule9_reduction Laws.real

theorem rule9_fractional_complex : rule9.HoldsF .complex := rule9_reduction Laws.complex

theorem rule10_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals := by
  refine L.reduction (derivative% rule10) rfl (by decide) fun env hc x hF => ?_
  simp only [rule10, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp8 := L.shift (v := x) (e := m + (k1 : 𝕜)) (r := P.pow x m * x ^ k1) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H10 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H10, hp1.1⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨hp3.1, ⟨⟨H10, hp1.1⟩, hp2.1⟩, H13⟩,
      H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H10)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule10_fractional_real : rule10.HoldsF .real := rule10_reduction Laws.real

theorem rule10_fractional_complex : rule10.HoldsF .complex := rule10_reduction Laws.complex

theorem rule11_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule11.conditions rule11.body rule11.result rule11.integrals := by
  refine L.reduction (derivative% rule11) rfl (by decide) fun env hc x hF => ?_
  simp only [rule11, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, ⟨k1, rfl⟩, Hg1, Hg2, -, -, Ho2, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H10 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift₂ (v := x) (e := m + q) (r := P.pow x m * P.pow x q) 1 1 0 H9 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp9 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * x ^ k1) (-1) k1 H10 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp10.2, hp11.2]
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H10, hp1.1⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨hp3.1, ⟨⟨H10, hp1.1⟩, hp2.1⟩, H13⟩,
      H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H10)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H13)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2) = D1 at *
  generalize eD2 : m + p * (2 * (k1 : 𝕜) + -1 * q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rule11_fractional_real : rule11.HoldsF .real := rule11_reduction Laws.real

theorem rule11_fractional_complex : rule11.HoldsF .complex := rule11_reduction Laws.complex

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, -, -, Ho3, Ho4, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb2 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹
      * x)) 1 (1 - k1) H8 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp4 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * x ^ k1) (-1) k1 H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb4 : x ^ (-k1) = (x ^ k1)⁻¹ := hz3
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  have hz4 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb5 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := hz4
  have hp6 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹ * (x ^ k1
      * x⁻¹)) (-1) (k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb5]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz4)
  have hz5 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb6 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz5
  have hp9 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb6]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m
      * (x ^ k1)⁻¹) 1 (-k1) H8 rfl
      (by push_cast; ring) (by rw [hb4]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2] at H12 ⊢
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp12 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp11.2, hp12.2]
  have hn1 : q - (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho3 Ho4
      (by push_cast; linear_combination -h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show ((k1 : 𝕜) + -1 * q) * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (q - (k1 : 𝕜)) * (4 * a
        * c - b ^ 2) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn2)) (hn3)
  refine ⟨⟨⟨hp10.1, hp4.1⟩, ⟨⟨H9, hp1.1⟩, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨⟨H9, hp1.1⟩, hp2.1⟩,
      hp11.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : (k1 : 𝕜) + -1 * q ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : (k1 : 𝕜) + -1 * q = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real .real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex .complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, ⟨k1, rfl⟩, Hg1, Ho2, Ho3, -, -, Ho4, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := hz1
  have hp2 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹
      * (x ^ k1) ^ 2) (-1) (2 * k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift₂ (v := x) (e := m + -1 * q + 1) (r := P.pow x m * (P.pow x q)⁻¹
      * x) 1 (-1) 1 H8 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := m + -1 * q + 1 + -1) (r := P.pow x m
      * (P.pow x q)⁻¹) 1 (-1) 0 H8 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2 * x⁻¹ := hz3
  have hp7 := L.shift (v := x) (e := 2 * (k1 : 𝕜) + -1 * q + -1) (r := (P.pow x q)⁻¹
      * ((x ^ k1) ^ 2 * x⁻¹)) (-1) (2 * k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : x ^ k1 = x ^ k1 := rfl
  have hp8 := L.shift₂ (v := x) (e := m + (k1 : 𝕜) + -1 * q) (r := P.pow x m * (P.pow x q)⁻¹
      * x ^ k1) 1 (-1) k1 H8 H9
      rfl (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := x) (e := (k1 : 𝕜) + -1 * q) (r := (P.pow x q)⁻¹ * x ^ k1) (-1) k1 H9 rfl
      (by push_cast; ring) (by rw [hb3]; simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  have hp10 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) p * (a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.shift (v := a * P.pow x q + b * x ^ k1 + c * ((P.pow x q)⁻¹
      * (x ^ k1) ^ 2)) (e := p + 1 + -1) (r := P.pow (a * P.pow x q + b * x ^ k1 + c
      * ((P.pow x q)⁻¹ * (x ^ k1) ^ 2)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp10.2, hp11.2]
  have hn1 : m + p * q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho4 Ho4
      (by push_cast; linear_combination -h)
  have hn2 : a * (m + p * q + 1) ≠ 0 := by
    rw [show a * (m + p * q + 1) = a * (m + p * q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨⟨hp8.1, hp9.1⟩, ⟨⟨H9, hp1.1⟩, hp2.1⟩, H12⟩, ⟨⟨⟨hp3.1, ⟨⟨H9, hp1.1⟩, hp2.1⟩, hp10.1⟩,
      hn2⟩, hn2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : m + p * q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x q = X2 at *
  generalize x ^ k1 = X3 at *
  generalize P.pow (a * X2 + b * X3 + c * (X2⁻¹ * X3 ^ 2)) p = X4 at *
  generalize eD1 : m + p * q + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real .real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨H1, ⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := (a + b + c) * P.pow x r) (e := p) (r := P.pow
      (a * P.pow x r + b * P.pow x r + c * P.pow x r) p) 1 0 H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H1, H2, hp1.1⟩

theorem rule1_fractional_real : rule1.HoldsF .real := rule1_reduction Laws.real

theorem rule1_fractional_complex : rule1.HoldsF .complex := rule1_reduction Laws.complex

end

end OSR.Rubi.S1_2_4_2
