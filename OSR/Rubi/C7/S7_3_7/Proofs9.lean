module

public import OSR.Rubi.C7.S7_3_7.Stated2
public import OSR.Toolkit.ArctanhByParts
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.LawsWithHeads

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 7.3.7: `arctanh (c + d tan x)` and `arctanh (c + d cot x)`, over ℂ

The arctanh of a number on its branch cut has no value, so nothing has to be left out.
-/

namespace OSR.Rubi.S7_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule51_v2fractional_complex : CRule.HoldsFX rule51.heads rule51 .complex := by
  refine ⟨by simp [Supported, rule51.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule51.heads) (by simp [rule51.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule51.x rule51.conditions rule51.body rule51.result rule51.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule51] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex := by
  refine ⟨by simp [Supported, rule52.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule52.heads) (by simp [rule52.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule52.x rule52.conditions rule52.body rule52.result rule52.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule52] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex := by
  refine ⟨by simp [Supported, rule53.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule53.heads) (by simp [rule53.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule53.x rule53.conditions rule53.body rule53.result rule53.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule53] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex := by
  refine ⟨by simp [Supported, rule54.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule54.heads) (by simp [rule54.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule54.x rule54.conditions rule54.body rule54.result rule54.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule54] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨_, hq⟩ := hc
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex := by
  refine ⟨by simp [Supported, rule55.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule55.heads) (by simp [rule55.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule55.x rule55.conditions rule55.body rule55.result rule55.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule55] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d"),
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex := by
  refine ⟨by simp [Supported, rule56.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule56.heads) (by simp [rule56.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule56.x rule56.conditions rule56.body rule56.result rule56.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule56] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d"),
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d")), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex := by
  refine ⟨by simp [Supported, rule57.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule57.heads) (by simp [rule57.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule57.x rule57.conditions rule57.body rule57.result rule57.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule57] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d")),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d"), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex := by
  refine ⟨by simp [Supported, rule58.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule58.heads) (by simp [rule58.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule58.x rule58.conditions rule58.body rule58.result rule58.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule58] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d")),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d"), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex := by
  refine ⟨by simp [Supported, rule59.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule59.heads) (by simp [rule59.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule59.x rule59.conditions rule59.body rule59.result rule59.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule59] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex := by
  refine ⟨by simp [Supported, rule60.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule60.heads) (by simp [rule60.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule60.x rule60.conditions rule60.body rule60.result rule60.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule60] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule61_v2fractional_complex : CRule.HoldsFX rule61.heads rule61 .complex := by
  refine ⟨by simp [Supported, rule61.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule61.heads) (by simp [rule61.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule61.x rule61.conditions rule61.body rule61.result rule61.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule61] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex := by
  refine ⟨by simp [Supported, rule62.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule62.heads) (by simp [rule62.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule62.x rule62.conditions rule62.body rule62.result rule62.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule62] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩⟩ := hc
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, e⟩ := R.fraction two h1 (κ := -(Complex.I * env "b")) (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule63_v2fractional_complex : CRule.HoldsFX rule63.heads rule63 .complex := by
  refine ⟨by simp [Supported, rule63.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule63.heads) (by simp [rule63.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule63.x rule63.conditions rule63.body rule63.result rule63.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule63] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex := by
  refine ⟨by simp [Supported, rule64.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule64.heads) (by simp [rule64.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule64.x rule64.conditions rule64.body rule64.result rule64.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule64] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExpRatio.tan hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).tan = Complex.tan := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + -1 * Complex.I * env "d") (q := 1 + -1 * env "c" + Complex.I * env "d")
    (r := 1 + env "c" + Complex.I * env "d") (s := 1 + env "c" + -1 * Complex.I * env "d") (j := 1) one_ne_zero (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => Complex.I * env "b" * (1 - env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(Complex.I * env "b" * (1 + env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex := by
  refine ⟨by simp [Supported, rule65.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule65.heads) (by simp [rule65.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule65.x rule65.conditions rule65.body rule65.result rule65.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule65] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).1 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹, _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex := by
  refine ⟨by simp [Supported, rule66.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule66.heads) (by simp [rule66.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  have A := InvCalc.complexWith E
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  change AntiderivRecHoldsF _ _ rule66.x rule66.conditions rule66.body rule66.result rule66.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule66] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0⟩ := hc
  have R := (ExpRatio.cot hT).general
  have k1 : (Interp.complex.withExt E).exp = Complex.exp := rfl
  have k2 : (Interp.complex.withExt E).fn .cot = Complex.cot := rfl
  simp only [k1, k2] at hT hs w0 ⊢
  obtain ⟨h1, hA⟩ := (hasDerivAt_arctanh_of A (R.hasDerivAt (env "c") (env "d"))).2 w0 hs
  obtain ⟨n1, n2, e⟩ := R.fractions two h1 (κ := -(Complex.I * env "b")) (p := 1 + -1 * env "c" + Complex.I * env "d") (q := -1 * (1 + -1 * env "c" + -1 * Complex.I * env "d"))
    (r := 1 + env "c" + -1 * Complex.I * env "d") (s := -1 * (1 + env "c" + Complex.I * env "d")) (j := -1) (neg_ne_zero.2 one_ne_zero) (by ring) (by ring) (by ring) (by ring) (by ring)
  beta_reduce at hA e
  rw [e] at hA
  have hm1 : (PowerExt.complexWith E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -(Complex.I * env "b" * (1 - env "c" - Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹),
    fun _ => Complex.I * env "b" * (1 + env "c" + Complex.I * env "d") * (env "f" * (env "m" + 1))⁻¹, _, fun _ _ _ => by ring, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ?_, ?_, ?_, ?_⟩
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, w0, hm1, m1, f0, hi', n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

end OSR.Rubi.S7_3_7
