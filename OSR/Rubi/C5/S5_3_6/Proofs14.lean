module

public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.ConjugatePowers

@[expose] public section

/-! # Rubi section 5.3.6: `exp(n arctan(w))` as powers of `1 - i w` and `1 + i w`

Off the cut of `1 + w²` it is `(1 - i w)^(i n/2)/(1 + i w)^(i n/2)` (`conjugatePowers_arctan`).  Where `i n/2` is an integer, this holds
at every point where `arctan(w)` has a value (`exp_arctan_int`), and these rules leave out no cut. -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule1.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule1.heads) (by simp [rule1.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨_, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule2.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule2.heads) (by simp [rule2.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule2, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  have e1 := C.root L (k := Complex.I * env "n" * 2⁻¹) (r := (Complex.I * env "n" + 1) * 2⁻¹)
    (s := (Complex.I * env "n" + -1 * 1) * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · linear_combination -(offLogPower E).pow t (env "m") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule3.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨_, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule4.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hm, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule5_v2fractional_complex : CRule.HoldsFX rule5.heads rule5 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule5.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule5.heads) (by simp [rule5.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule5, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t) (V := 1 + env "d" * t * (env "c")⁻¹) hp hc0
    (by field_simp) hU
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule6.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule6.heads) (by simp [rule6.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule6, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule14.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule14.heads) (by simp [rule14.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule14, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.left_only L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + -1 * Complex.I * env "n" * 2⁻¹)
    (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(offLogPower E).pow (env "c") (env "p") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule15.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule15.heads) (by simp [rule15.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule15, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(offLogPower E).pow (env "c") (env "p") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule24.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule24.heads) (by simp [rule24.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule24, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.left_only L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + -1 * Complex.I * env "n" * 2⁻¹)
    (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(offLogPower E).pow (env "c") (env "p") * (offLogPower E).pow t (env "m") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule25_v2fractional_complex : CRule.HoldsFX rule25.heads rule25 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule25.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule25.heads) (by simp [rule25.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule25, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hm, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(offLogPower E).pow (env "c") (env "p") * (offLogPower E).pow t (env "m") * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule29_v2fractional_complex : CRule.HoldsFX rule29.heads rule29 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule29.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule29.heads) (by simp [rule29.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule29, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have eZ : 1 + env "a" ^ 2 * t ^ 2 = 1 + (env "a" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, hp, hc0⟩ := hc
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t ^ 2) (V := 1 + (env "a" * t) ^ 2) hp hc0
    (by rw [hd]; ring) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(offLogPower E).pow (env "c") (env "p") * (offLog E).ext.fn "u" [t] * e1

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule37.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_of_nonzero "c" (cutThin_of_moves (by decide)) fun env h0 _ v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
      rw [((Laws.complexWith E).read _ _).1]
      read_rule
      rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
      simp) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule37.heads) (by simp [rule37.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule37, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨_, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * env "c" + -1 * Complex.I * env "b" * env "c" * t = 1 + -(Complex.I * (env "c" * (env "a" + env "b" * t))) := by ring
  have eB : 1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * t = 1 + Complex.I * (env "c" * (env "a" + env "b" * t)) := by ring
  have eZ : 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 = 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule39.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_of_nonzero "c" (cutThin_of_moves (by decide)) fun env h0 _ v hv e he => by
      obtain rfl := List.mem_singleton.1 he
      refine ⟨definedF_one_add_sq ((definedF_within _ (by decide)).1 hv), ?_⟩
      rw [((Laws.complexWith E).read _ _).1]
      read_rule
      rw [(Function.update_of_ne (by decide) v env).trans h0, zero_mul]
      simp) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule39.heads) (by simp [rule39.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule39, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hU, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" * env "c" + -1 * Complex.I * env "b" * env "c" * t = 1 + -(Complex.I * (env "c" * (env "a" + env "b" * t))) := by ring
  have eB : 1 + Complex.I * env "a" * env "c" + Complex.I * env "b" * env "c" * t = 1 + Complex.I * (env "c" * (env "a" + env "b" * t)) := by ring
  have eZ : 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 = 1 + (env "c" * (env "a" + env "b" * t)) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · ring

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rule40_v2fractional_complex : CRule.HoldsFX rule40.heads rule40 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule40.heads, Heads.imaginaryUnit])
    (fun _ _ => cutThin_of_moves (by decide)) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule40.heads) (by simp [rule40.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  simp only [rule40, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hs⟩ := ht
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * t = 1 + -(Complex.I * (env "a" + env "b" * t)) := by ring
  have eB : 1 + Complex.I * env "a" + Complex.I * env "b" * t = 1 + Complex.I * (env "a" + env "b" * t) := by ring
  have eZ : 1 + (env "a" + env "b" * t) ^ 2 = 1 + (env "a" + env "b" * t) ^ 2 := by ring
  obtain ⟨z1, z2⟩ := C.root_defined L
  simp only [hi, eA, eB, eZ, X]
  obtain ⟨hd, he, hp, b0, a1⟩ := hc
  have c1 : env "c" * (1 + env "a" ^ 2)⁻¹ ≠ 0 := by
    refine mul_ne_zero (fun c0 => ?_) (inv_ne_zero a1)
    rw [c0, mul_zero, zero_add, mul_assoc, neg_one_mul, neg_eq_zero] at he
    have h1 := (mul_eq_zero.1 he).resolve_right a1
    rw [h1, mul_zero] at hd
    have h2 := (mul_eq_zero.1 hd).resolve_left b0
    exact L.pow.ne_zero _ _ hU (by rw [c0, h1, h2]; ring)
  obtain ⟨d1, d2, e2⟩ := L.split_constant J (U := env "c" + env "d" * t + env "e" * t ^ 2) (V := 1 + (env "a" + env "b" * t) ^ 2) (hp.imp_right And.right) c1
    (by 
      field_simp
      refine mul_left_cancel₀ (pow_ne_zero 2 b0) ?_
      linear_combination (1 + env "a" ^ 2) * env "b" * t * hd + (-(2 * env "a" * env "b" * t + env "b" ^ 2 * t ^ 2)) * he) hU
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [C.left, C.right, (C.prod _).1, L.pow_ne (C.left _), L.pow_ne (C.right _), z1, z2, *]
  · simp [*]
  · rw [e2]; linear_combination -(offLogPower E).pow (env "c" * (1 + env "a" ^ 2)⁻¹) (env "p") * (offLog E).ext.fn "u" [t] * e1

/-- For an integer `i n/2` no cut is left out. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex := by
  refine ⟨by simp [Supported, rule9.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule9.heads) (by simp [rule9.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule9] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hu, hU⟩, hA⟩ := ht
  obtain ⟨_, k, hk⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_arctan_int E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  · simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · ring

/-- For an integer `i n/2` no cut is left out. -/
theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex := by
  refine ⟨by simp [Supported, rule16.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule16.heads) (by simp [rule16.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule16] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hU, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_arctan_int E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + -1 * Complex.I * env "n" * 2⁻¹ = env "p" + ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have dp : (PowerExt.complexWith E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + -(k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (-k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (-k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => env "c" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExt.complexWith E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

/-- For an integer `i n/2` no cut is left out. -/
theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex := by
  refine ⟨by simp [Supported, rule17.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule17.heads) (by simp [rule17.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule17] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hU, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_arctan_int E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + Complex.I * env "n" * 2⁻¹ = env "p" + ((k : ℤ) : ℂ) := by rw [← hk]
  have dp : (PowerExt.complexWith E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + (k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => (env "c" ^ k)⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExt.complexWith E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

/-- For an integer `i n/2` no cut is left out. -/
theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex := by
  refine ⟨by simp [Supported, rule26.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule26.heads) (by simp [rule26.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule26] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hm, hU⟩, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_arctan_int E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + -1 * Complex.I * env "n" * 2⁻¹ = env "p" + ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have dp : (PowerExt.complexWith E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + -(k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (-k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (-k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => env "c" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExt.complexWith E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

/-- For an integer `i n/2` no cut is left out. -/
theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex := by
  refine ⟨by simp [Supported, rule27.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule27.heads) (by simp [rule27.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule27] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hm, hU⟩, hA⟩ := ht
  obtain ⟨hd, ⟨_, k, hk⟩, hc0⟩ := hc
  obtain ⟨a0, b0, X⟩ := exp_arctan_int E hA k hk
  have eA : 1 + -1 * Complex.I * env "a" * t = 1 + -(Complex.I * (env "a" * t)) := by ring
  have eB : 1 + Complex.I * env "a" * t = 1 + Complex.I * (env "a" * t) := by ring
  have hk2 : Complex.I * env "n" = ((2 * k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  have hU0 := L.pow.ne_zero _ _ hU
  have eU : env "c" + env "d" * t ^ 2 = env "c" * ((1 + -(Complex.I * (env "a" * t))) * (1 + Complex.I * (env "a" * t))) := by
    rw [hd]; linear_combination env "c" * (env "a" * t) ^ 2 * Complex.I_sq
  have ep : env "p" + Complex.I * env "n" * 2⁻¹ = env "p" + ((k : ℤ) : ℂ) := by rw [← hk]
  have dp : (PowerExt.complexWith E).powDefined (env "c" + env "d" * t ^ 2) (env "p" + (k : ℂ)) := by
    exact_mod_cast L.pow.shift_defined _ _ (k) hU
  have e1 := L.pow.pow_add_int _ (env "p") (k) hU0
  have c1 := zpow_ne_zero k hc0
  have d2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).powDefined u (2 * (k : ℂ)) := fun u h => by
    exact_mod_cast L.pow.int_defined _ (2 * k) h
  have q2 : ∀ u : ℂ, u ≠ 0 → (PowerExt.complexWith E).pow u (2 * (k : ℂ)) ≠ 0 := fun u h => L.pow_ne (d2 u h)
  have d3 := d2 _ a0
  have d4 := d2 _ b0
  have d5 := q2 _ b0
  clear hd d2 q2
  simp only [ep, hk]
  simp only [hk2]
  simp only [eA, eB, X, hk, L.pow.pow_int]
  have a1 := zpow_ne_zero k a0
  have b1 := zpow_ne_zero k b0
  have DA := fun j => L.pow.int_defined _ j a0
  have DB := fun j => L.pow.int_defined _ j b0
  refine ⟨fun _ => 0, fun _ => (env "c" ^ k)⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · clear eU; simp [DA, DB, a0, b0, a1, b1, zpow_ne_zero _ b0, *]
  · simp [L.pow.int_defined _ k hc0, zpow_ne_zero k hc0, *]
  · rw [e1, zero_add]
    generalize (PowerExt.complexWith E).pow (env "c" + env "d" * t ^ 2) (env "p") = w
    rw [eU]
    simp only [zpow_neg, mul_zpow, two_mul, zpow_add₀ a0, zpow_add₀ b0]
    generalize (1 + -(Complex.I * (env "a" * t))) ^ k = x at *
    generalize (1 + Complex.I * (env "a" * t)) ^ k = y at *
    generalize env "c" ^ k = z at *
    field_simp

end OSR.Rubi.S5_3_6
