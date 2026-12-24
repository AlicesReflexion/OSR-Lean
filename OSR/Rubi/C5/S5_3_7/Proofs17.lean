module

public import OSR.Rubi.C5.S5_3_7.Stated2
public import OSR.Rubi.C5.S5_3_7.Stated
public import OSR.Toolkit.ArctanByParts
public import OSR.Toolkit.ErrorIntegrals

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 5.3.7: `arctan (c + d tanh x)` and `arctan (c + d coth x)`, over ℂ
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule53_source_v2fractional_complex : CRule.HoldsFX rule53_source.heads rule53_source .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule53_source.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule53_source] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExpRatio.tanh hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule53_source.x rule53_source.conditions rule53_source.body rule53_source.result rule53_source.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule53_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule54_v2fractional_complex : CRule.HoldsFX rule54.heads rule54 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule54.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule54] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExpRatio.tanh hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule54.x rule54.conditions rule54.body rule54.result rule54.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule54] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule55_source_v2fractional_complex : CRule.HoldsFX rule55_source.heads rule55_source .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule55_source.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule55_source] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExpRatio.coth hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule55_source.x rule55_source.conditions rule55_source.body rule55_source.result rule55_source.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule55_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule56_v2fractional_complex : CRule.HoldsFX rule56.heads rule56 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule56.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule56] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨hq, b0⟩ := hc
    have R := ExpRatio.coth hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule56.x rule56.conditions rule56.body rule56.result rule56.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule56] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨hq, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule57_v2fractional_complex : CRule.HoldsFX rule57.heads rule57 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule57.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule57.heads) (by simp [rule57.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule57] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.tanh hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule57.heads) (by simp [rule57.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule57.x rule57.conditions rule57.body rule57.result rule57.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule57] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule58_v2fractional_complex : CRule.HoldsFX rule58.heads rule58 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule58.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule58.heads) (by simp [rule58.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule58] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.tanh hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule58.heads) (by simp [rule58.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule58.x rule58.conditions rule58.body rule58.result rule58.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule58] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule59_v2fractional_complex : CRule.HoldsFX rule59.heads rule59 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule59.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule59.heads) (by simp [rule59.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule59] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hT, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.coth hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule59.heads) (by simp [rule59.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule59.x rule59.conditions rule59.body rule59.result rule59.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule59] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hT, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule60_v2fractional_complex : CRule.HoldsFX rule60.heads rule60 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule60.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule60.heads) (by simp [rule60.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule60] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨d0, b0⟩ := hc
    have R := ExpRatio.coth hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule60.heads) (by simp [rule60.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule60.x rule60.conditions rule60.body rule60.result rule60.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule60] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨d0, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
  have hAU := (hasDerivAt_id' t).fun_mul hA
  refine ⟨_, fun _ => _, fun _ => _, _, fun _ _ _ => rfl, hAU, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hi', hT, w0, hs, n1, n2, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule61_source_v2fractional_complex : CRule.HoldsFX rule61_source.heads rule61_source .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule61_source.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule61_source] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExpRatio.tanh hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule61_source.x rule61_source.conditions rule61_source.body rule61_source.result rule61_source.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule61_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule62_v2fractional_complex : CRule.HoldsFX rule62.heads rule62 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule62.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule62] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExpRatio.tanh hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule62.x rule62.conditions rule62.body rule62.result rule62.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule62] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule63_source_v2fractional_complex : CRule.HoldsFX rule63_source.heads rule63_source .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule63_source.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule63_source] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExpRatio.coth hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne (E := E) hs) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule63_source.x rule63_source.conditions rule63_source.body rule63_source.result rule63_source.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule63_source] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, hA⟩ := R.arctan_one hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule64_v2fractional_complex : CRule.HoldsFX rule64.heads rule64 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule64.heads]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    simp only [rule64] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, hq, b0⟩ := hc
    have R := ExpRatio.coth hT
    have d0 : env "d" ≠ 0 := R.coeff_ne (one_add_sq_ne_of_inv w0 (one_add_sq_ne (E := E) hs)) rfl ((congrArg (· ^ 2) (by ring)).trans hq)
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule64.x rule64.conditions rule64.body rule64.result rule64.integrals
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule64] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, hq, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, hA⟩ := R.arccot_one w0 hs (κ := env "b") (p := env "c" + -1 * env "d") (q := -1 * env "c") hq (by ring) (by ring) (by ring)
  have hm1 : (offLogPower E).powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.deriv_pow (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul hA).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · simp only [hT, w0, hs, n1, hm1, m1, f0, ne_eq, true_and, and_true, not_false_eq_true, and_self, or_true, mul_ne_zero_iff, mul_eq_zero, or_self]
  · field_simp
    ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule65_v2fractional_complex : CRule.HoldsFX rule65.heads rule65 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule65.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule65.heads) (by simp [rule65.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule65] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.tanh hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule65.heads) (by simp [rule65.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule65.x rule65.conditions rule65.body rule65.result rule65.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule65] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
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
theorem rule66_v2fractional_complex : CRule.HoldsFX rule66.heads rule66 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule66.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule66.heads) (by simp [rule66.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule66] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.tanh hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule66.heads) (by simp [rule66.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule66.x rule66.conditions rule66.body rule66.result rule66.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule66] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.tanh hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .tanh = Complex.tanh := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := Complex.I + -1 * env "c" + -1 * env "d")
    (r := Complex.I + env "c" + -1 * env "d") (s := Complex.I + env "c" + env "d") (j := Complex.I) Complex.I_ne_zero (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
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
theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule67.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule67.heads) (by simp [rule67.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule67] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, hT, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.coth hT
    exact ⟨_, hT, R.hasDerivAt _ _, R.slope_ne d0 (mul_ne_zero two_ne_zero b0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule67.heads) (by simp [rule67.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule67.x rule67.conditions rule67.body rule67.result rule67.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule67] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, hT, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs ⊢
  obtain ⟨n1, n2, hA⟩ := R.arctan hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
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
theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex := by
  refine holdsFX_offCut (by decide) (by simp [Supported, rule68.heads, Heads.imaginaryUnit]) (fun E hE => ?_) fun E hE => ?_
  · refine cutThin_arctan_of_deriv fun env hc t ht => ?_
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule68.heads) (by simp [rule68.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule68] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
    obtain ⟨m1, f0, d0, b0⟩ := hc
    have R := ExpRatio.coth hT
    exact ⟨_, ⟨hT, w0⟩, (R.hasDerivAt _ _).fun_inv w0, div_ne_zero (neg_ne_zero.2 (R.slope_ne d0 (mul_ne_zero two_ne_zero b0))) (pow_ne_zero 2 w0)⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule68.heads) (by simp [rule68.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  change AntiderivRecHoldsF _ _ rule68.x rule68.conditions rule68.body rule68.result rule68.integrals
  refine L.rec_two (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule68] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  obtain ⟨hm, ⟨hT, w0⟩, hs⟩ := ht
  obtain ⟨m1, f0, d0, b0⟩ := hc
  have R := ExpRatio.coth hT
  have k1 : (offLog E).exp = Complex.exp := rfl
  have k2 : (offLog E).arctan = Complex.arctan := rfl
  have k3 : (offLog E).fn .coth = FnC.coth := rfl
  simp only [k1, k2, k3] at hT hs w0 ⊢
  obtain ⟨n1, n2, hA⟩ := R.arccot w0 hs (κ := -1 * Complex.I * env "b")
    (p := Complex.I + -1 * env "c" + env "d") (q := -1 * (Complex.I + -1 * env "c" + -1 * env "d"))
    (r := Complex.I + env "c" + -1 * env "d") (s := -1 * (Complex.I + env "c" + env "d")) (j := (-Complex.I)) (neg_ne_zero.2 Complex.I_ne_zero) (by ring)
    (by linear_combination -(env "c" - env "d") * Complex.I_sq) (by linear_combination (env "c" + env "d") * Complex.I_sq)
    (by linear_combination (env "c" - env "d") * Complex.I_sq) (by linear_combination -(env "c" + env "d") * Complex.I_sq)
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
