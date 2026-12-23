module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C4.S4_7_7.Stated
public import OSR.Rule
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.ReductionExponent
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_7

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #26.** -/
theorem expOnePlusCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hC : ∀ v, I.cos (2 * v) = 2 * I.cos v ^ 2 - 1) :
    AntiderivRecHolds I "x" rule28.conditions rule28.body rule28.result
      rule28.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule28])
  have heq := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0))
    (by simp [rule28])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule28, Defined, eval, hkn] at h
  have hneg : n < 0 := Toolkit.int_lt hlt hkn 0 (by simpa [Cond.Holds, Defined, eval] using hgt.2.2)
  have hg : env "g" = env "f" := by
    simp [Cond.Holds, Defined, eval] at heq
    linear_combination -heq
  have h2n : I.toInt? (2 * env "n") = some (2 * n) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkn]; push_cast; ring)
  have hid : ∀ w, env "f" + env "g" * I.cos (env "d" + env "e" * w) =
      2 * env "f" * I.cos (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 := by
    intro w
    rw [hg, show env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, hC]
    ring
  have hD : ∀ w, Defined I (Function.update env "x" w) rule28.body →
      env "f" + env "g" * I.cos (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    have h2 := h.2
    simp [Defined, eval, hkn, hneg] at h2
    exact h2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hne := hD w hw
    rw [hid w] at hne
    refine ⟨hw.1, ?_⟩
    simp [Defined, eval, h2n, Toolkit.toInt_neg_one]
    intro _ h0
    exact hne (by rw [h0]; ring)
  · have hne := hD t hF.self_of_nhds
    rw [hid t] at hne
    have hf0 : env "f" ≠ 0 := fun h => hne (by rw [h]; ring)
    exact Eventually.of_forall fun _ => by
      simp [rule28, Defined, eval, recEnv, hkn, hf0]
  · simp only [rule28, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule28.integrals.map (·.1)) Φ "x" w)
        rule28.result) = fun w => 2 ^ n * env "f" ^ n * Φ "I1" w := by
      funext w
      simp [rule28, eval, recEnv, hkn]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rule28, eval, hkn, h2n, Toolkit.toInt_neg_one]
    rw [hid t, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow]
    ring

theorem rule28_real : rule28.Holds .real :=
  expOnePlusCos_holds Interp.real Interp.real_lt_rat fun v => Real.cos_two_mul v

theorem rule28_complex : rule28.Holds .complex :=
  expOnePlusCos_holds Interp.complex Interp.complex_lt_rat fun v => Complex.cos_two_mul v

/-- **4.7.7 #27.** -/
theorem expOneMinusCos_holds [CharZero 𝕜] (I : Interp 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hC : ∀ v, I.cos (2 * v) = 1 - 2 * I.sin v ^ 2) :
    AntiderivRecHolds I "x" rule29.conditions rule29.body rule29.result
      rule29.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rule29])
  have heq := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0))
    (by simp [rule29])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule29, Defined, eval, hkn] at h
  have hneg : n < 0 := Toolkit.int_lt hlt hkn 0 (by simpa [Cond.Holds, Defined, eval] using hgt.2.2)
  have hg : env "g" = -env "f" := by
    simp [Cond.Holds, Defined, eval] at heq
    linear_combination heq
  have h2n : I.toInt? (2 * env "n") = some (2 * n) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkn]; push_cast; ring)
  have hid : ∀ w, env "f" + env "g" * I.cos (env "d" + env "e" * w) =
      2 * env "f" * I.sin (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 := by
    intro w
    rw [hg, show env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, hC]
    ring
  have hD : ∀ w, Defined I (Function.update env "x" w) rule29.body →
      env "f" + env "g" * I.cos (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    have h2 := h.2
    simp [Defined, eval, hkn, hneg] at h2
    exact h2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hne := hD w hw
    rw [hid w] at hne
    refine ⟨hw.1, ?_⟩
    simp [Defined, eval, h2n, Toolkit.toInt_neg_one]
    intro _ h0
    exact hne (by rw [h0]; ring)
  · have hne := hD t hF.self_of_nhds
    rw [hid t] at hne
    have hf0 : env "f" ≠ 0 := fun h => hne (by rw [h]; ring)
    exact Eventually.of_forall fun _ => by
      simp [rule29, Defined, eval, recEnv, hkn, hf0]
  · simp only [rule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule29.integrals.map (·.1)) Φ "x" w)
        rule29.result) = fun w => 2 ^ n * env "f" ^ n * Φ "I1" w := by
      funext w
      simp [rule29, eval, recEnv, hkn]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rule29, eval, hkn, h2n, Toolkit.toInt_neg_one]
    rw [hid t, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow]
    ring

theorem rule29_real : rule29.Holds .real :=
  expOneMinusCos_holds Interp.real Interp.real_lt_rat fun v => by
    simp only [Interp.real]
    rw [Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq v

theorem rule29_complex : rule29.Holds .complex :=
  expOneMinusCos_holds Interp.complex Interp.complex_lt_rat fun v => by
    simp only [Interp.complex]
    rw [Complex.cos_two_mul]; linear_combination 2 * Complex.sin_sq_add_cos_sq v

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #34**: linearity of the numerator. -/
theorem expLinCosOverSin_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule36.conditions rule36.body rule36.result rule36.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rule36, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rule36, Defined]
  · simp only [rule36, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule36.integrals.map (·.1)) Φ "x" w)
        rule36.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule36, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rule36, eval, Toolkit.toInt_neg_one]
    ring

theorem rule36_real : rule36.Holds .real := expLinCosOverSin_holds Interp.real

theorem rule36_complex : rule36.Holds .complex := expLinCosOverSin_holds Interp.complex

/-- **4.7.7 #35**: linearity of the numerator. -/
theorem expLinSinOverCos_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rule37, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rule37, Defined]
  · simp only [rule37, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule37.integrals.map (·.1)) Φ "x" w)
        rule37.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rule37, eval, recEnv]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rule37, eval, Toolkit.toInt_neg_one]
    ring

theorem rule37_real : rule37.Holds .real := expLinSinOverCos_holds Interp.real

theorem rule37_complex : rule37.Holds .complex := expLinSinOverCos_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule41` where the denominators of the result are not zero. -/
def rule41_nondegenerate : CRule := {rule41 with
  id := rule41.id ++ "_nondegenerate"
  conditions := rule41.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule41_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule41_nondegenerate.conditions rule41_nondegenerate.body
        rule41_nondegenerate.result rule41_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule41_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule41_nondegenerate, rule41, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, ExpSmooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hn1)
  refine ⟨⟨⟨hp1.1, H9⟩, hp1.1, H9⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (H1) (H7)⟩, H9⟩, mul_ne_zero (H1)
      (H7)⟩, hb1, mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.sin (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.cos (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule41_nondegenerate_fractional_real : rule41_nondegenerate.HoldsF .real :=
    rule41_nondegenerate_reduction Laws.real (.real .none)

theorem rule41_nondegenerate_fractional_complex : rule41_nondegenerate.HoldsF .complex :=
    rule41_nondegenerate_reduction Laws.complex (.complex .none)

/-- `rule42` where the denominators of the result are not zero. -/
def rule42_nondegenerate : CRule := {rule42 with
  id := rule42.id ++ "_nondegenerate"
  conditions := rule42.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rule42_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) (K : ExpBase I P) :
    AntiderivRecHoldsF I P "x" rule42_nondegenerate.conditions rule42_nondegenerate.body
        rule42_nondegenerate.result rule42_nondegenerate.integrals := by
  refine L.reduction_exp (derivative% rule42_nondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rule42_nondegenerate, rule42, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, ExpSmooth, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hn1)
  refine ⟨⟨⟨hp1.1, H9⟩, hp1.1, H9⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (H1) (H7)⟩, H9⟩, mul_ne_zero (H1)
      (H7)⟩, hb1, mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.cos (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.sin (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule42_nondegenerate_fractional_real : rule42_nondegenerate.HoldsF .real :=
    rule42_nondegenerate_reduction Laws.real (.real .none)

theorem rule42_nondegenerate_fractional_complex : rule42_nondegenerate.HoldsF .complex :=
    rule42_nondegenerate_reduction Laws.complex (.complex .none)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule28_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule28, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.cos (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (-1 + 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hq - 2 * f * L.fn.sq
        (d * 2⁻¹ + e * x * 2⁻¹)
  have h3 := L.pow.ne_zero _ _ h2
  rw [e1] at h3 ⊢
  have hf : f ≠ 0 := fun h => h3 (by rw [h]; ring)
  have hs : I.cos (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => h3 (by rw [h]; ring)
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  rw [e2]
  refine ⟨⟨h1, L.pow.int_defined _ _ hs⟩, ⟨L.pow.int_defined _ _ two_ne_zero,
      L.pow.int_defined _ _ hf⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, zpow_mul]
  rw [zpow_ofNat, ← zpow_natCast, zpow_comm]
  ring

theorem rule28_fractional_real : rule28.HoldsF .real := rule28_linear Laws.real

theorem rule28_fractional_complex : rule28.HoldsF .complex := rule28_linear Laws.complex

theorem rule29_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule29.conditions rule29.body rule29.result rule29.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp [rule29, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hq, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have e1 : f + g * I.cos (d + e * x) = 2 * f * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h := L.fn.cos_two (d * 2⁻¹ + e * x * 2⁻¹)
    rw [show 2 * (d * 2⁻¹ + e * x * 2⁻¹) = d + e * x by ring] at h
    rw [h]
    linear_combination (1 - 2 * I.sin (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) * hq
  have h3 := L.pow.ne_zero _ _ h2
  rw [e1] at h3 ⊢
  have hf : f ≠ 0 := fun h => h3 (by rw [h]; ring)
  have hs : I.sin (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := fun h => h3 (by rw [h]; ring)
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; rfl
  rw [e2]
  refine ⟨⟨h1, L.pow.int_defined _ _ hs⟩, ⟨L.pow.int_defined _ _ two_ne_zero,
      L.pow.int_defined _ _ hf⟩, ?_⟩
  simp only [L.pow.pow_int, mul_zpow, zpow_mul]
  rw [zpow_ofNat, ← zpow_natCast, zpow_comm]
  ring

theorem rule29_fractional_real : rule29.HoldsF .real := rule29_linear Laws.real

theorem rule29_fractional_complex : rule29.HoldsF .complex := rule29_linear Laws.complex

end

end OSR.Rubi.S4_7_7
