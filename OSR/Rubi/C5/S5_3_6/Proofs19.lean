module

public import OSR.Rubi.C5.S5_3_6.Stated2
public import OSR.Toolkit.BranchCutSubstitution
public import OSR.Toolkit.ConjugatePowers
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.OffLogLaws
public import OSR.Toolkit.ReciprocalPowers

@[expose] public section

/-! # Rubi section 5.3.6: `arctan(1/w)` and `arctan(w)`, with integer exponents, and corrected forms of three rules -/

namespace OSR.Rubi.S5_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

private theorem sign_cancel {s i a b f x y : ℂ} (h : s * s = 1) (hi : i ≠ 0) (hb : b ≠ 0) :
    0 + s * x * (f * y * (s * a * i⁻¹) * (b * i⁻¹)⁻¹) = f * (x * y) * (a * b⁻¹) := by
  field_simp
  linear_combination f * x * y * a * h

private theorem scale_cancel {x y z w g t f q v e : ℂ} (h : v * e = z * w) (h' : x * y = g * t) (hg : g ≠ 0) (ht : t ≠ 0) :
    0 + q * g⁻¹ * (f * t⁻¹ * (x * w) * (y * z)) = f * (q * v) * e := by
  rw [show f * (q * v) * e = f * q * (v * e) by ring, h]
  field_simp
  linear_combination f * q * z * w * h'
/-- The rational functions of `w` and of `1/w` that the exponentials are: `1 - i/w = (1 + i w)/(i w)`, and `1 + i/w = -(1 - i w)/(i w)`. -/
private theorem exp_arctan_reciprocal {w u : ℂ} (hw : w ≠ 0) 
    (a2 : 1 + -(Complex.I * w) ≠ 0) (b2 : 1 + Complex.I * w ≠ 0) (k : ℤ) :
    0 + (-1) ^ k * (u * ((1 + -(Complex.I * w)) ^ (-k) * ((1 + Complex.I * w) ^ (-k))⁻¹)) =
      u * ((1 + -(Complex.I * w⁻¹)) ^ k * ((1 + Complex.I * w⁻¹) ^ k)⁻¹) := by
  have e1 : 1 + -(Complex.I * w⁻¹) = (1 + Complex.I * w) * (Complex.I * w)⁻¹ := by
    field_simp [Complex.I_ne_zero]
    linear_combination -Complex.I_sq
  have e2 : 1 + Complex.I * w⁻¹ = -1 * (1 + -(Complex.I * w)) * (Complex.I * w)⁻¹ := by
    field_simp [Complex.I_ne_zero]
    linear_combination Complex.I_sq
  have hi := zpow_ne_zero k (mul_ne_zero Complex.I_ne_zero hw)
  have h2 := zpow_ne_zero k a2
  have h3 := zpow_ne_zero k b2
  have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_zpow]; norm_num
  have h5 : ((-1 : ℂ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  rw [e1, e2, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
  generalize (-1 : ℂ) ^ k = s at *
  field_simp
  linear_combination u * (1 + Complex.I * w) ^ k * h4

/-- For an integer `i n/2` no cut is left out. -/
theorem rule43_v2fractional_complex : CRule.HoldsFX rule43.heads rule43 .complex := by
  refine ⟨by simp [Supported, rule43.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule43.heads) (by simp [rule43.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule43] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hu, w0, hA⟩ := ht
  obtain ⟨_, k, hk⟩ := hc
  have hw : env "a" * t ≠ 0 := w0
  obtain ⟨a1, b1, X⟩ := exp_arctan_int E hA k hk
  have hB : env "a" * t ≠ Complex.I ∧ env "a" * t ≠ -Complex.I :=
    ⟨fun h => hA.2 (by rw [h, Complex.inv_I]), fun h => hA.1 (by rw [h, inv_neg, Complex.inv_I, neg_neg])⟩
  have hk' : Complex.I * (-1 * env "n") * 2⁻¹ = ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  obtain ⟨a2, b2, Y⟩ := exp_arctan_int E hB (-k) hk'
  have dk := L.pow.int_defined (-1) k (by norm_num)
  simp only [hk, X, Y, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => (-1) ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨hu, hB⟩, ⟨hi', .inr dk⟩, ?_⟩
  exact (exp_arctan_reciprocal hw a2 b2 k)

/-- For an integer `i n/2` no cut is left out. -/
theorem rule72_v2fractional_complex : CRule.HoldsFX rule72.heads rule72 .complex := by
  refine ⟨by simp [Supported, rule72.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule72.heads) (by simp [rule72.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule72] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hu, w0, hA⟩ := ht
  obtain ⟨_, k, hk⟩ := hc
  have hw : env "c" * (env "a" + env "b" * t) ≠ 0 := w0
  obtain ⟨a1, b1, X⟩ := exp_arctan_int E hA k hk
  have hB : env "c" * (env "a" + env "b" * t) ≠ Complex.I ∧ env "c" * (env "a" + env "b" * t) ≠ -Complex.I :=
    ⟨fun h => hA.2 (by rw [h, Complex.inv_I]), fun h => hA.1 (by rw [h, inv_neg, Complex.inv_I, neg_neg])⟩
  have hk' : Complex.I * (-1 * env "n") * 2⁻¹ = ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  obtain ⟨a2, b2, Y⟩ := exp_arctan_int E hB (-k) hk'
  have dk := L.pow.int_defined (-1) k (by norm_num)
  simp only [hk, X, Y, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => (-1) ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨hu, hB⟩, ⟨hi', .inr dk⟩, ?_⟩
  exact (exp_arctan_reciprocal hw a2 b2 k)

/-- `rule8` with `arctan` for `arctanh` in the integrand and `(-1)^(i n/2)` for `(-1)^(n/2)` in the result. -/
def rule8_corrected : CRule := {rule8 with
  id := rule8.id ++ "_corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.var "c") (.var "p"))) (.var "I1"))
  conditions := [.int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0)]}

/-- The heads `rule8_corrected` uses, with their registered meanings. -/
noncomputable def rule8_corrected.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- For an integer `i n/2` no cut is left out. -/
theorem rule8_corrected_v2fractional_complex : CRule.HoldsFX rule8_corrected.heads rule8_corrected .complex := by
  refine ⟨by simp [Supported, rule8_corrected.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (Laws.complexWith E).rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule8_corrected.heads) (by simp [rule8_corrected.heads]) hE
  replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := Laws.complexWith E
  simp only [rule8_corrected, rule8] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hu, t0, hU⟩, hA⟩ := ht
  obtain ⟨⟨_, k, hk⟩, hp, hc0, a0⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.split_constant (PowerIdentities.complexWith E) (V := 1 + env "d" * (env "c" * t)⁻¹) hp hc0 (by field_simp) hU
  have hw := mul_ne_zero a0 t0
  obtain ⟨a1, b1, X⟩ := exp_arctan_int E hA k hk
  have dk := L.pow.int_defined (-1) k (by norm_num)
  have i0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero a0) t0
  have e1 : 1 + -1 * 1 * (Complex.I * env "a" * t)⁻¹ = -1 * (1 + -(Complex.I * (env "a" * t))) * (Complex.I * env "a" * t)⁻¹ := by
    field_simp
    ring
  have e2 : 1 + 1 * (Complex.I * env "a" * t)⁻¹ = (1 + Complex.I * (env "a" * t)) * (Complex.I * env "a" * t)⁻¹ := by
    field_simp
    ring
  have n1 : 1 + -1 * 1 * (Complex.I * env "a" * t)⁻¹ ≠ 0 := by
    rw [e1]; exact mul_ne_zero (mul_ne_zero (by norm_num) a1) (inv_ne_zero i0)
  have n2 : 1 + 1 * (Complex.I * env "a" * t)⁻¹ ≠ 0 := by rw [e2]; exact mul_ne_zero b1 (inv_ne_zero i0)
  have h3 := zpow_ne_zero k n2
  simp only [hk, X, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => (-1) ^ k * (PowerExt.complexWith E).pow (env "c") (env "p"), 0, fun v z => by ring,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · have q1 : 1 + -(Complex.I * env "a" * t)⁻¹ ≠ 0 := by simpa [-mul_inv_rev] using n1
    have q2 : 1 + (Complex.I * env "a" * t)⁻¹ ≠ 0 := by simpa [-mul_inv_rev] using n2
    simp [-mul_inv_rev, hu, t0, hc0, d2, hi', a0, L.pow.int_defined _ _ q1, L.pow.int_defined _ _ q2, zpow_ne_zero k q2]
  · simp [hi', dk, d1]
  · have i1 := zpow_ne_zero k i0
    have b2 := zpow_ne_zero k b1
    have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_zpow]; norm_num
    rw [d3, e1, e2, mul_zpow, mul_zpow, mul_zpow, inv_zpow]
    exact sign_cancel h4 i1 b2

/-- `rule47` with the exponents `i n/2` in the new integral, where RUBI has `n/2`. -/
def rule47_corrected : CRule := {rule47 with
  id := rule47.id ++ "_corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  conditions := []
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]}

/-- The heads `rule47_corrected` uses, with their registered meanings. -/
noncomputable def rule47_corrected.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule47_corrected_v2fractional_complex : CRule.HoldsFX rule47_corrected.heads rule47_corrected .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule47_corrected.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule47_corrected.heads) (by simp [rule47_corrected.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule47_corrected, rule47] at hc ht ⊢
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
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2]
    field_simp

/-- `rule49` with the exponents `i n/2` in the new integral, where RUBI has `n/2`, and the factor `x^m (1/x)^m`, which RUBI leaves out. -/
def rule49_corrected : CRule := {rule49 with
  id := rule49.id ++ "_corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  conditions := []
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]}

/-- The heads `rule49_corrected` uses, with their registered meanings. -/
noncomputable def rule49_corrected.heads : List OSR.HeadSem := [OSR.Heads.imaginaryUnit]

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule49_corrected_v2fractional_complex : CRule.HoldsFX rule49_corrected.heads rule49_corrected .complex := by
  refine holdsFX_offCut_subst (by decide) (by simp [Supported, rule49_corrected.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  refine L.subst_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule49_corrected.heads) (by simp [rule49_corrected.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule49_corrected, rule49] at hc ht ⊢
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
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2]
    field_simp
  · simp [t0, *]
  · linear_combination -z * r4

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rule67_v2fractional_complex : CRule.HoldsFX rule67.heads rule67 .complex := by
  refine holdsFX_offCut_near_rec (n := "I1") (by decide) rfl (by simp [Supported, rule67.heads, Heads.imaginaryUnit])
    (fun E _ => cutThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have L := Laws.offLog E
  have J := PowerIdentities.offLog E
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule67.heads) (by simp [rule67.heads]) hE
  replace hi : (offLog E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (offLog E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rule67, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, _, hU⟩, w0, _⟩, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  simp only [hi] at hc ⊢
  obtain ⟨hcd, hp, ⟨j, hj⟩, _, k, hk⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.split_constant J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have hs' : env "p" + -1 * Complex.I * env "n" * 2⁻¹ = ((j - k : ℤ) : ℂ) := by push_cast; rw [← hj, ← hk]; ring
  have e1 := C.both L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := (k : ℂ)) (s := ((j - k : ℤ) : ℂ))
    (by rw [← hk]) (by rw [← hs']; ring)
  have i0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero a0) t0
  have eA : 1 + Complex.I * env "a" * t = Complex.I * env "a" * t * (1 + -(Complex.I * (env "a" * t)⁻¹)) := by
    field_simp
    linear_combination Complex.I_sq
  have eB : -1 + Complex.I * env "a" * t = Complex.I * env "a" * t * (1 + Complex.I * (env "a" * t)⁻¹) := by
    field_simp
    linear_combination -Complex.I_sq
  have A0 := L.pow.ne_zero _ _ (C.left 1)
  have B0 := L.pow.ne_zero _ _ (C.right 1)
  have n1 : 1 + Complex.I * env "a" * t ≠ 0 := by rw [eA]; exact mul_ne_zero i0 A0
  have n2 : -1 + Complex.I * env "a" * t ≠ 0 := by rw [eB]; exact mul_ne_zero i0 B0
  have g0 := mul_ne_zero Complex.I_ne_zero a0
  simp only [hj, hk, hs', X, L.pow.pow_int]
  have g1 := zpow_ne_zero j g0
  have g2 := zpow_ne_zero j t0
  refine ⟨fun _ => 0, fun _ => (offLogPower E).pow (env "c") (env "p") * ((Complex.I * env "a") ^ j)⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hu, hi', g2, L.pow.int_defined _ _ t0, L.pow.int_defined _ _ n1, L.pow.int_defined _ _ n2, true_and, or_true, not_false_eq_true,
      and_true, and_self, a0]
  · simp only [hi', d1, g1, L.pow.int_defined _ _ g0, true_and, or_true, not_false_eq_true, and_true, and_self, forall_const, implies_true]
  · rw [L.pow.pow_int, L.pow.pow_int] at e1
    rw [d3, eA, eB, mul_zpow _ _ k, mul_zpow _ _ (j - k)]
    have e3 : (Complex.I * env "a" * t) ^ (j - k) * (Complex.I * env "a" * t) ^ k = (Complex.I * env "a") ^ j * t ^ j := by
      rw [← zpow_add₀ i0, sub_add_cancel, mul_zpow]
    exact scale_cancel e1 e3 g1 g2

end OSR.Rubi.S5_3_6
