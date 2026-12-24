module

public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ReciprocalPowers

@[expose] public section

/-! # Rubi section 5.3.6: exponentials of `arctan(1/(a x))` with the substitution `y = 1/x`

With `w = 1/(a x)` the exponential is `(1 - i w)^(i n/2) (1 + i w)^(-i n/2)` off the cut of `1 + w²`. -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule44_v2fractional_complex : CRule.HoldsFX rule44.heads rule44 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule44.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule44.heads) (by simp [rule44.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule44] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1]
    simp only [inv_pow]
    field_simp

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule45.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule45.heads) (by simp [rule45.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule45] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2]
    field_simp

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule46.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule46.heads) (by simp [rule46.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule46] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · simp only [inv_pow]
    field_simp

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule48_v2fractional_complex : CRule.HoldsFX rule48.heads rule48 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule48.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule48.heads) (by simp [rule48.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule48] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨z1, z2⟩ := C.root_defined L
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [e1, r2]
    field_simp
  · simp [t0, *]
  · linear_combination -z * r4

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule52.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨(offLogPower E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule52.heads) (by simp [rule52.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule52] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨_, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3]
    simp only [inv_pow]
    field_simp
  · simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule53_v2fractional_complex : CRule.HoldsFX rule53.heads rule53 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule53.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨(offLogPower E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule53.heads) (by simp [rule53.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule53] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule55_v2fractional_complex : CRule.HoldsFX rule55.heads rule55 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule55.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨(offLogPower E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule55.heads) (by simp [rule55.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule55] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + env "d" * t⁻¹ * (env "c")⁻¹) hp hc0 (by field_simp) hU
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2]
    field_simp
  · simp [t0, *]
  · linear_combination -(offLogPower E).pow (env "c") (env "p") * z * r4

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule68_v2fractional_complex : CRule.HoldsFX rule68.heads rule68 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule68.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨(offLogPower E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule68.heads) (by simp [rule68.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule68] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨_, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  obtain ⟨hcd, hp⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, mul_assoc, e1]
    simp only [inv_pow]
    field_simp
  · clear hcd; simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule69_v2fractional_complex : CRule.HoldsFX rule69.heads rule69 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule69.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨(offLogPower E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule69.heads) (by simp [rule69.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule69] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  obtain ⟨hcd, hp⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, ← e1]
    field_simp
  · clear hcd; simp [t0, *]
  · ring

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule70_v2fractional_complex : CRule.HoldsFX rule70.heads rule70 .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule70.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") (by decide) fun env hc => ⟨(offLogPower E).pow (env "c") (env "p"), fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule70.heads) (by simp [rule70.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule70] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _, hU⟩, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  obtain ⟨hcd, hp⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [d3, r2, ← e1]
    field_simp
  · clear hcd; simp [t0, *]
  · linear_combination -(offLogPower E).pow (env "c") (env "p") * z * r4

end OSR.Rubi.S5_3_6
