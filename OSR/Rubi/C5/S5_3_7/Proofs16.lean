module

public import OSR.Rubi.C5.S5_3_7.Stated2
public import OSR.Toolkit.ArctanByParts
public import OSR.Toolkit.ErrorIntegrals

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 5.3.7: `arctan (c + d tan x)` and `arctan (c + d cot x)`, over ℂ
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule29.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule29.heads) (by simp [rule29.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule29] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.tan hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule29.heads) (by simp [rule29.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule29.x rule29.conditions rule29.body rule29.result rule29.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule29] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule30_v2fractional_complex : CRule.HoldsFX rule30.heads rule30 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule30.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule30.heads) (by simp [rule30.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule30] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.tan hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule30.heads) (by simp [rule30.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule30.x rule30.conditions rule30.body rule30.result rule30.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule30] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule31_v2fractional_complex : CRule.HoldsFX rule31.heads rule31 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule31.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule31.heads) (by simp [rule31.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule31] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.cot hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule31.heads) (by simp [rule31.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule31.x rule31.conditions rule31.body rule31.result rule31.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule31] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule32_v2fractional_complex : CRule.HoldsFX rule32.heads rule32 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule32.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule32.heads) (by simp [rule32.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule32] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.cot hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule32.heads) (by simp [rule32.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule32.x rule32.conditions rule32.body rule32.result rule32.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule32] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule33_v2fractional_complex : CRule.HoldsFX rule33.heads rule33 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule33.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule33.heads) (by simp [rule33.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule33] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.tan hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule33.heads) (by simp [rule33.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule33.x rule33.conditions rule33.body rule33.result rule33.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule33] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule34_v2fractional_complex : CRule.HoldsFX rule34.heads rule34 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule34.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule34.heads) (by simp [rule34.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule34] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.tan hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule34.heads) (by simp [rule34.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule34.x rule34.conditions rule34.body rule34.result rule34.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule34] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule35_v2fractional_complex : CRule.HoldsFX rule35.heads rule35 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule35.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule35.heads) (by simp [rule35.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule35] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.cot hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule35.heads) (by simp [rule35.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule35.x rule35.conditions rule35.body rule35.result rule35.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule35] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule36.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule36.heads) (by simp [rule36.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule36] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.cot hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule36.heads) (by simp [rule36.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule36.x rule36.conditions rule36.body rule36.result rule36.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule36] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule37.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule37.heads) (by simp [rule37.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule37] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.tan hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule37.heads) (by simp [rule37.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule37.x rule37.conditions rule37.body rule37.result rule37.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule37] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule38_v2fractional_complex : CRule.HoldsFX rule38.heads rule38 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule38.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule38.heads) (by simp [rule38.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule38] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.tan hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule38.heads) (by simp [rule38.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule38.x rule38.conditions rule38.body rule38.result rule38.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule38] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := Complex.I * env "b") (p := env "c" + Complex.I * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule39.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule39.heads) (by simp [rule39.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule39] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.cot hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule39.heads) (by simp [rule39.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule39.x rule39.conditions rule39.body rule39.result rule39.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule39] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule40.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule40.heads) (by simp [rule40.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule40] at hc ht ⊢
    read_rule at hc ht ⊢
    simp only [hi] at hc
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
    have R := ExpRatio.cot hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule40.heads) (by simp [rule40.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule40.x rule40.conditions rule40.body rule40.result rule40.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule40] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, ⟨_, hq⟩, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := Complex.I * env "b") (p := env "c" + -1 * Complex.I * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule41.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule41.heads) (by simp [rule41.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule41] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.tan hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule41.heads) (by simp [rule41.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule41.x rule41.conditions rule41.body rule41.result rule41.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule41] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule42_v2fractional_complex : CRule.HoldsFX rule42.heads rule42 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule42.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule42.heads) (by simp [rule42.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule42] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.tan hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule42.heads) (by simp [rule42.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule42.x rule42.conditions rule42.body rule42.result rule42.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule42] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.tan hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).tan = Complex.tan := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + -1 * env "d") (q := 1 + Complex.I * env "c" + env "d")
    (r := 1 + -1 * Complex.I * env "c" + env "d") (s := 1 + -1 * Complex.I * env "c" + -1 * env "d") (j := 1) one_ne_zero (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule43.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule43.heads) (by simp [rule43.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule43] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.cot hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule43.heads) (by simp [rule43.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule43.x rule43.conditions rule43.body rule43.result rule43.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule43] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule44.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule44.heads) (by simp [rule44.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule44] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.cot hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule44.heads) (by simp [rule44.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule44.x rule44.conditions rule44.body rule44.result rule44.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule44] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.cot hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .cot = Complex.cot := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := env "b")
    (p := 1 + Complex.I * env "c" + env "d") (q := -1 * (1 + Complex.I * env "c" + -1 * env "d"))
    (r := 1 + -1 * Complex.I * env "c" + -1 * env "d") (s := -1 * (1 + -1 * Complex.I * env "c" + env "d")) (j := (-1)) (neg_ne_zero.2 one_ne_zero) (by linear_combination env "b" * Complex.I_sq)
    (by linear_combination env "d" * Complex.I_sq) (by linear_combination env "d" * Complex.I_sq)
    (by linear_combination -env "d" * Complex.I_sq) (by linear_combination -env "d" * Complex.I_sq)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

end OSR.Rubi.S5_3_7
