module

public import OSR.Rubi.C7.S7_3_7.Stated
public import OSR.Toolkit.ArctanhByParts
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.LawsWithHeads

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 7.3.7: `arctanh (c + d tanh x)`, `arctanh (c + d coth x)`, `arctanh (tan x)`, and `arctanh (cot x)`

The arctanh of a number on its branch cut has no value, so nothing has to be left out.
-/

namespace OSR.Rubi.S7_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule27_source.x rule27_source.conditions rule27_source.body rule27_source.result rule27_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule27_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule27_source_v2fractional_real : CRule.HoldsFX rule27_source.heads rule27_source .real :=
  ⟨by simp [Supported, rule27_source.heads], fun E _ => rule27_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule27_source_v2fractional_complex : CRule.HoldsFX rule27_source.heads rule27_source .complex :=
  ⟨by simp [Supported, rule27_source.heads], fun E _ => rule27_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule28_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule28.x rule28.conditions rule28.body rule28.result rule28.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule28] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule28_v2fractional_real : CRule.HoldsFX rule28.heads rule28 .real :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule28_v2fractional_complex : CRule.HoldsFX rule28.heads rule28 .complex :=
  ⟨by simp [Supported, rule28.heads], fun E _ => rule28_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule29_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule29_source.x rule29_source.conditions rule29_source.body rule29_source.result rule29_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule29_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule29_source_v2fractional_real : CRule.HoldsFX rule29_source.heads rule29_source .real :=
  ⟨by simp [Supported, rule29_source.heads], fun E _ => rule29_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule29_source_v2fractional_complex : CRule.HoldsFX rule29_source.heads rule29_source .complex :=
  ⟨by simp [Supported, rule29_source.heads], fun E _ => rule29_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule30_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule30.x rule30.conditions rule30.body rule30.result rule30.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule30] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have hq := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule30_v2fractional_real : CRule.HoldsFX rule30.heads rule30 .real :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex :=
  ⟨by simp [Supported, rule30.heads], fun E _ => rule30_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule31_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule31_source.x rule31_source.conditions rule31_source.body rule31_source.result rule31_source.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule31_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d"),
    fun _ => -(env "b" * (1 + env "c" + env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule31_source_v2fractional_real : CRule.HoldsFX rule31_source.heads rule31_source .real :=
  ⟨by simp [Supported, rule31_source.heads], fun E _ => rule31_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule31_source_v2fractional_complex : CRule.HoldsFX rule31_source.heads rule31_source .complex :=
  ⟨by simp [Supported, rule31_source.heads], fun E _ => rule31_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule32_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule32.x rule32.conditions rule32.body rule32.result rule32.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule32] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d"),
    fun _ => -(env "b" * (1 + env "c" + env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule32_v2fractional_real : CRule.HoldsFX rule32.heads rule32 .real :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex :=
  ⟨by simp [Supported, rule32.heads], fun E _ => rule32_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule33_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule33_source.x rule33_source.conditions rule33_source.body rule33_source.result rule33_source.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule33_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d"),
    fun _ => -(env "b" * (1 - env "c" - env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule33_source_v2fractional_real : CRule.HoldsFX rule33_source.heads rule33_source .real :=
  ⟨by simp [Supported, rule33_source.heads], fun E _ => rule33_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule33_source_v2fractional_complex : CRule.HoldsFX rule33_source.heads rule33_source .complex :=
  ⟨by simp [Supported, rule33_source.heads], fun E _ => rule33_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule34_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule34.x rule34.conditions rule34.body rule34.result rule34.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule34] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d"),
    fun _ => -(env "b" * (1 - env "c" - env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule34_v2fractional_real : CRule.HoldsFX rule34.heads rule34 .real :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex :=
  ⟨by simp [Supported, rule34.heads], fun E _ => rule34_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule35_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule35_miscellaneous.x rule35_miscellaneous.conditions rule35_miscellaneous.body rule35_miscellaneous.result rule35_miscellaneous.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule35_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule35_miscellaneous_v2fractional_real : CRule.HoldsFX rule35_miscellaneous.heads rule35_miscellaneous .real :=
  ⟨by simp [Supported, rule35_miscellaneous.heads], fun E _ => rule35_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule35_miscellaneous_v2fractional_complex : CRule.HoldsFX rule35_miscellaneous.heads rule35_miscellaneous .complex :=
  ⟨by simp [Supported, rule35_miscellaneous.heads], fun E _ => rule35_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule35_v2fractional_real : CRule.HoldsFX rule35.heads rule35 .real := rule35_miscellaneous_v2fractional_real

theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex := rule35_miscellaneous_v2fractional_complex

theorem rule36_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule36_miscellaneous.x rule36_miscellaneous.conditions rule36_miscellaneous.body rule36_miscellaneous.result rule36_miscellaneous.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule36_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule36_miscellaneous_v2fractional_real : CRule.HoldsFX rule36_miscellaneous.heads rule36_miscellaneous .real :=
  ⟨by simp [Supported, rule36_miscellaneous.heads], fun E _ => rule36_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule36_miscellaneous_v2fractional_complex : CRule.HoldsFX rule36_miscellaneous.heads rule36_miscellaneous .complex :=
  ⟨by simp [Supported, rule36_miscellaneous.heads], fun E _ => rule36_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real := rule36_miscellaneous_v2fractional_real

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex := rule36_miscellaneous_v2fractional_complex

theorem rule37_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule37_source.x rule37_source.conditions rule37_source.body rule37_source.result rule37_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule37_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule37_source_v2fractional_real : CRule.HoldsFX rule37_source.heads rule37_source .real :=
  ⟨by simp [Supported, rule37_source.heads], fun E _ => rule37_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule37_source_v2fractional_complex : CRule.HoldsFX rule37_source.heads rule37_source .complex :=
  ⟨by simp [Supported, rule37_source.heads], fun E _ => rule37_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule38_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule38.x rule38.conditions rule38.body rule38.result rule38.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule38] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule38_v2fractional_real : CRule.HoldsFX rule38.heads rule38 .real :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex :=
  ⟨by simp [Supported, rule38.heads], fun E _ => rule38_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule39_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule39.x rule39.conditions rule39.body rule39.result rule39.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule39] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads], fun E _ => rule39_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule39_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule39_miscellaneous.x rule39_miscellaneous.conditions rule39_miscellaneous.body rule39_miscellaneous.result rule39_miscellaneous.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule39_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule39_miscellaneous_v2fractional_real : CRule.HoldsFX rule39_miscellaneous.heads rule39_miscellaneous .real :=
  ⟨by simp [Supported, rule39_miscellaneous.heads], fun E _ => rule39_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule39_miscellaneous_v2fractional_complex : CRule.HoldsFX rule39_miscellaneous.heads rule39_miscellaneous .complex :=
  ⟨by simp [Supported, rule39_miscellaneous.heads], fun E _ => rule39_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule39_listRule37_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule39_listRule37.x rule39_listRule37.conditions rule39_listRule37.body rule39_listRule37.result rule39_listRule37.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule39_listRule37] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule39_listRule37_v2fractional_real : CRule.HoldsFX rule39_listRule37.heads rule39_listRule37 .real :=
  ⟨by simp [Supported, rule39_listRule37.heads], fun E _ => rule39_listRule37_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule39_listRule37_v2fractional_complex : CRule.HoldsFX rule39_listRule37.heads rule39_listRule37 .complex :=
  ⟨by simp [Supported, rule39_listRule37.heads], fun E _ => rule39_listRule37_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule40_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule40.x rule40.conditions rule40.body rule40.result rule40.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule40] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule40_v2fractional_real : CRule.HoldsFX rule40.heads rule40 .real :=
  ⟨by simp [Supported, rule40.heads], fun E _ => rule40_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex :=
  ⟨by simp [Supported, rule40.heads], fun E _ => rule40_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule40_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule40_miscellaneous.x rule40_miscellaneous.conditions rule40_miscellaneous.body rule40_miscellaneous.result rule40_miscellaneous.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule40_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule40_miscellaneous_v2fractional_real : CRule.HoldsFX rule40_miscellaneous.heads rule40_miscellaneous .real :=
  ⟨by simp [Supported, rule40_miscellaneous.heads], fun E _ => rule40_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule40_miscellaneous_v2fractional_complex : CRule.HoldsFX rule40_miscellaneous.heads rule40_miscellaneous .complex :=
  ⟨by simp [Supported, rule40_miscellaneous.heads], fun E _ => rule40_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule40_listRule38_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule40_listRule38.x rule40_listRule38.conditions rule40_listRule38.body rule40_listRule38.result rule40_listRule38.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule40_listRule38] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.tanh F (F.tanh_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := 1 + -1 * env "c" + -1 * env "d")
    (r := 1 + env "c" + -1 * env "d") (s := 1 + env "c" + env "d") (j := 1) one_ne_zero (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule40_listRule38_v2fractional_real : CRule.HoldsFX rule40_listRule38.heads rule40_listRule38 .real :=
  ⟨by simp [Supported, rule40_listRule38.heads], fun E _ => rule40_listRule38_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule40_listRule38_v2fractional_complex : CRule.HoldsFX rule40_listRule38.heads rule40_listRule38 .complex :=
  ⟨by simp [Supported, rule40_listRule38.heads], fun E _ => rule40_listRule38_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule41_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule41.x rule41.conditions rule41.body rule41.result rule41.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule41] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads], fun E _ => rule41_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule41_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule41_miscellaneous.x rule41_miscellaneous.conditions rule41_miscellaneous.body rule41_miscellaneous.result rule41_miscellaneous.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule41_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule41_miscellaneous_v2fractional_real : CRule.HoldsFX rule41_miscellaneous.heads rule41_miscellaneous .real :=
  ⟨by simp [Supported, rule41_miscellaneous.heads], fun E _ => rule41_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule41_miscellaneous_v2fractional_complex : CRule.HoldsFX rule41_miscellaneous.heads rule41_miscellaneous .complex :=
  ⟨by simp [Supported, rule41_miscellaneous.heads], fun E _ => rule41_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule41_listRule39_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule41_listRule39.x rule41_listRule39.conditions rule41_listRule39.body rule41_listRule39.result rule41_listRule39.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule41_listRule39] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule41_listRule39_v2fractional_real : CRule.HoldsFX rule41_listRule39.heads rule41_listRule39 .real :=
  ⟨by simp [Supported, rule41_listRule39.heads], fun E _ => rule41_listRule39_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule41_listRule39_v2fractional_complex : CRule.HoldsFX rule41_listRule39.heads rule41_listRule39 .complex :=
  ⟨by simp [Supported, rule41_listRule39.heads], fun E _ => rule41_listRule39_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule42_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule42.x rule42.conditions rule42.body rule42.result rule42.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule42] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule42_v2fractional_real : CRule.HoldsFX rule42.heads rule42 .real :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex :=
  ⟨by simp [Supported, rule42.heads], fun E _ => rule42_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule42_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule42_miscellaneous.x rule42_miscellaneous.conditions rule42_miscellaneous.body rule42_miscellaneous.result rule42_miscellaneous.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule42_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule42_miscellaneous_v2fractional_real : CRule.HoldsFX rule42_miscellaneous.heads rule42_miscellaneous .real :=
  ⟨by simp [Supported, rule42_miscellaneous.heads], fun E _ => rule42_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule42_miscellaneous_v2fractional_complex : CRule.HoldsFX rule42_miscellaneous.heads rule42_miscellaneous .complex :=
  ⟨by simp [Supported, rule42_miscellaneous.heads], fun E _ => rule42_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule42_listRule40_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) (two : (2 : 𝕜) ≠ 0) :
    AntiderivRecHoldsF I P rule42_listRule40.x rule42_listRule40.conditions rule42_listRule40.body rule42_listRule40.result rule42_listRule40.integrals := by
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule42_listRule40] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := ExponentialRatio.coth F (F.coth_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -env "b") (p := 1 + -1 * env "c" + env "d") (q := -1 * (1 + -1 * env "c" + -1 * env "d"))
    (r := 1 + env "c" + -1 * env "d") (s := -1 * (1 + env "c" + env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * mul_inv_cancel₀ two) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => env "b" * (1 + env "c" + env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * (1 - env "c" - env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule42_listRule40_v2fractional_real : CRule.HoldsFX rule42_listRule40.heads rule42_listRule40 .real :=
  ⟨by simp [Supported, rule42_listRule40.heads], fun E _ => rule42_listRule40_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E) two_ne_zero⟩

theorem rule42_listRule40_v2fractional_complex : CRule.HoldsFX rule42_listRule40.heads rule42_listRule40 .complex :=
  ⟨by simp [Supported, rule42_listRule40.heads], fun E _ => rule42_listRule40_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E) two_ne_zero⟩

theorem rule43_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule43_miscellaneous.x rule43_miscellaneous.conditions rule43_miscellaneous.body rule43_miscellaneous.result rule43_miscellaneous.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule43_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hd, hr⟩ := tan_secant F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule43_miscellaneous_v2fractional_real : CRule.HoldsFX rule43_miscellaneous.heads rule43_miscellaneous .real :=
  ⟨by simp [Supported, rule43_miscellaneous.heads], fun E _ => rule43_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule43_miscellaneous_v2fractional_complex : CRule.HoldsFX rule43_miscellaneous.heads rule43_miscellaneous .complex :=
  ⟨by simp [Supported, rule43_miscellaneous.heads], fun E _ => rule43_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule43_v2fractional_real : CRule.HoldsFX rule43.heads rule43 .real := rule43_miscellaneous_v2fractional_real

theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex := rule43_miscellaneous_v2fractional_complex

theorem rule44_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule44.x rule44.conditions rule44.body rule44.result rule44.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule44] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hd, hr⟩ := tan_secant F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule44_v2fractional_real : CRule.HoldsFX rule44.heads rule44 .real :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex :=
  ⟨by simp [Supported, rule44.heads], fun E _ => rule44_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule45_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule45_source.x rule45_source.conditions rule45_source.body rule45_source.result rule45_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule45_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hd, hr⟩ := cot_secant F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule45_source_v2fractional_real : CRule.HoldsFX rule45_source.heads rule45_source .real :=
  ⟨by simp [Supported, rule45_source.heads], fun E _ => rule45_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule45_source_v2fractional_complex : CRule.HoldsFX rule45_source.heads rule45_source .complex :=
  ⟨by simp [Supported, rule45_source.heads], fun E _ => rule45_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule46_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule46.x rule46.conditions rule46.body rule46.result rule46.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule46] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hd, hr⟩ := cot_secant F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(env "b"), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun E _ => rule46_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule47_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule47.x rule47.conditions rule47.body rule47.result rule47.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule47] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := tan_secant F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads], fun E _ => rule47_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule47_miscellaneous_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule47_miscellaneous.x rule47_miscellaneous.conditions rule47_miscellaneous.body rule47_miscellaneous.result rule47_miscellaneous.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule47_miscellaneous] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := tan_secant F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule47_miscellaneous_v2fractional_real : CRule.HoldsFX rule47_miscellaneous.heads rule47_miscellaneous .real :=
  ⟨by simp [Supported, rule47_miscellaneous.heads], fun E _ => rule47_miscellaneous_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule47_miscellaneous_v2fractional_complex : CRule.HoldsFX rule47_miscellaneous.heads rule47_miscellaneous .complex :=
  ⟨by simp [Supported, rule47_miscellaneous.heads], fun E _ => rule47_miscellaneous_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule47_listRule45_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule47_listRule45.x rule47_listRule45.conditions rule47_listRule45.body rule47_listRule45.result rule47_listRule45.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule47_listRule45] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := tan_secant F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule47_listRule45_v2fractional_real : CRule.HoldsFX rule47_listRule45.heads rule47_listRule45 .real :=
  ⟨by simp [Supported, rule47_listRule45.heads], fun E _ => rule47_listRule45_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule47_listRule45_v2fractional_complex : CRule.HoldsFX rule47_listRule45.heads rule47_listRule45 .complex :=
  ⟨by simp [Supported, rule47_listRule45.heads], fun E _ => rule47_listRule45_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule48_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule48.x rule48.conditions rule48.body rule48.result rule48.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule48] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := tan_secant F (F.tan_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule48_v2fractional_real : CRule.HoldsFX rule48.heads rule48 .real :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex :=
  ⟨by simp [Supported, rule48.heads], fun E _ => rule48_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule49_source_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule49_source.x rule49_source.conditions rule49_source.body rule49_source.result rule49_source.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule49_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := cot_secant F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).1 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule49_source_v2fractional_real : CRule.HoldsFX rule49_source.heads rule49_source .real :=
  ⟨by simp [Supported, rule49_source.heads], fun E _ => rule49_source_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule49_source_v2fractional_complex : CRule.HoldsFX rule49_source.heads rule49_source .complex :=
  ⟨by simp [Supported, rule49_source.heads], fun E _ => rule49_source_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

theorem rule50_parts (L : Laws I P) (F : FunCalc I) (A : InvCalc I) :
    AntiderivRecHoldsF I P rule50.x rule50.conditions rule50.body rule50.result rule50.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule50] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  obtain ⟨hd, hr⟩ := cot_secant F (F.cot_ne _ hT)
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A hd).2 w0 hs
  obtain ⟨n1, e⟩ := hr h1
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule50_v2fractional_real : CRule.HoldsFX rule50.heads rule50 .real :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_parts (Laws.realWith E) (FunCalc.realWith E) (InvCalc.realWith E)⟩

theorem rule50_v2fractional_complex : CRule.HoldsFX rule50.heads rule50 .complex :=
  ⟨by simp [Supported, rule50.heads], fun E _ => rule50_parts (Laws.complexWith E) (FunCalc.complexWith E) (InvCalc.complexWith E)⟩

end OSR.Rubi.S7_3_7
