module

public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_4_2.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements
public import OSR.Toolkit.AffineSubstitution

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

end OSR.Rubi.S1_2_4_2
