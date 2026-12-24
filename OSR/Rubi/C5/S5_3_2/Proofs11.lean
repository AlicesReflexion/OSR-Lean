module

public import OSR.Rubi.C5.S5_3_2.Stated2
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.CutResultSeveral

@[expose] public section

/-!
# Rubi section 5.3.2: powers of `a + b arctan (c x)` over `x`, by parts
-/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of the arctangent and where the `arctanh` in the result has a value. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
      replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
      replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
      refine cutThin_cons_of_deriv (cutThin_of_deriv fun env hc t ht => ?_) fun env hc t hF => ?_
      · simp only [rule3] at hc ht
        read_rule at hc ht ⊢
        simp only [hi]
        have h1 := (hasDerivAt_id' t).const_mul (Complex.I * env "c")
        exact ⟨_, by tauto, h1, by simpa using hc⟩
      · refine ⟨fun v => 2 * (env "c" * v) * env "c", hF.mono fun v hv => ?_⟩
        have hv := hv.1
        simp only [rule3] at hc hv ⊢
        read_rule at hc hv ⊢
        have h1 : HasDerivAt (fun v => env "c" * v) (env "c") v := by simpa using (hasDerivAt_id' v).const_mul (env "c")
        have c0 : env "c" ≠ 0 := hc
        exact ⟨((h1).fun_pow 2 |>.const_add 1).congr_deriv (by push_cast; ring), mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero c0 hv.2)) c0⟩) fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have L := Laws.complexWith E
    simp only [rule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hA, hP⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => Complex.I * env "c" * v) (Complex.I * env "c") t := by
      simpa using (hasDerivAt_id' t).const_mul (Complex.I * env "c")
    have hsq := Complex.slitPlane_ne_zero hcut.1
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * v)) (env "p")) _ t := (L.deriv_pow (((hasDerivAt_arctan_near hd hcut.1).const_mul (env "b")).const_add (env "a")) (.inr hP))
    obtain ⟨k1, k2, k3⟩ := arctanh_moebius E hI hcut.2
    have c0 : env "c" ≠ 0 := hc
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * t)) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [m2, mul_one]
    refine ⟨_, fun _ => -1 * 2 * env "b" * env "c" * env "p", _, fun v z => ?_, (g3.const_mul 2).fun_mul k3, ?_, ?_, ?_⟩
    · ring
    · tauto
    · tauto
    · beta_reduce
      rw [mul_pow]
      field_simp
      ring

/-- Off the branch cut of the arctangent and where the `arctanh` in the result has a value. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
      replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
      replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
      refine cutThin_cons_of_deriv (cutThin_of_deriv fun env hc t ht => ?_) fun env hc t hF => ?_
      · simp only [rule4] at hc ht
        read_rule at hc ht ⊢
        simp only [hi]
        have h1 := (hasDerivAt_id' t).const_mul (-1 * Complex.I * env "c")
        exact ⟨_, by tauto, h1, by simpa using left_ne_zero_of_mul ht.1.1.1⟩
      · refine ⟨fun v => 2 * (env "c" * v)⁻¹ * (-env "c" / (env "c" * v) ^ 2), hF.mono fun v hv => ?_⟩
        have hv := hv.1
        simp only [rule4] at hc hv ⊢
        read_rule at hc hv ⊢
        have h1 : HasDerivAt (fun v => env "c" * v) (env "c") v := by simpa using (hasDerivAt_id' v).const_mul (env "c")
        have w0 := hv.1.1.1
        have c0 := left_ne_zero_of_mul w0
        exact ⟨w0, ((h1.fun_inv w0).fun_pow 2 |>.const_add 1).congr_deriv (by push_cast; ring), mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero w0)) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero _ w0))⟩) fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have L := Laws.complexWith E
    simp only [rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨⟨w0, hA⟩, hP⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => Complex.I * env "c" * v) (Complex.I * env "c") t := by
      simpa using (hasDerivAt_id' t).const_mul (Complex.I * env "c")
    have hsq := one_add_sq_ne_of_inv w0 (Complex.slitPlane_ne_zero hcut.1)
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * v)⁻¹) (env "p")) _ t := (L.deriv_pow (((hasDerivAt_arctan_inv hd w0 hcut.1).2.const_mul (env "b")).const_add (env "a")) (.inr hP))
    have g4 : Complex.I * env "c" * t ≠ 1 := fun h => hsq (by linear_combination (env "c" * t) ^ 2 * Complex.I_sq - (Complex.I * env "c" * t + 1) * h)
    have g5 : 1 + Complex.I * env "c" * t ≠ 0 := fun h => hsq (by linear_combination (env "c" * t) ^ 2 * Complex.I_sq - (Complex.I * env "c" * t - 1) * h)
    obtain ⟨k1, k2, k3⟩ := arccoth_moebius E hI (by convert hcut.2 using 1; ring) g5 g4
    have c0 := left_ne_zero_of_mul w0
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).arctan (env "c" * t)⁻¹) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [m2, mul_one]
    refine ⟨_, fun _ => 2 * env "b" * env "c" * env "p", _, fun v z => ?_, (g3.const_mul 2).fun_mul k3, ?_, ?_, ?_⟩
    · ring
    · tauto
    · tauto
    · beta_reduce
      rw [mul_pow]
      field_simp
      ring

end OSR.Rubi.S5_3_2
