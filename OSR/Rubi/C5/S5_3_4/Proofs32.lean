module

public import OSR.Rubi.C5.S5_3_4.Stated2
public import OSR.Toolkit.ArctanByParts
public import OSR.Toolkit.ArctanLogarithm

@[expose] public section

/-!
# Rubi section 5.3.4: the arctangent as two logarithms, over ℂ

`arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)`, for `w = c x^n` or `w = 1/(c x^n)`.  Only the half of the cut of the arctangent
where `1 - i w` is a negative real number is left out.
-/

namespace OSR.Rubi.S5_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivatives of `1 - i w` and `1 - i/w`. -/
theorem deriv_one_sub_I {w : ℂ → ℂ} {w' t : ℂ} (hw : HasDerivAt w w' t) (h : w' ≠ 0) :
    (HasDerivAt (fun v => 1 + -1 * Complex.I * w v) (-1 * Complex.I * w') t ∧ -1 * Complex.I * w' ≠ 0) ∧
      (w t ≠ 0 → HasDerivAt (fun v => 1 + -1 * Complex.I * (w v)⁻¹) (-1 * Complex.I * (-w' / w t ^ 2)) t ∧
        -1 * Complex.I * (-w' / w t ^ 2) ≠ 0) :=
  ⟨⟨(hw.const_mul _).const_add _, by simp [h]⟩, fun h0 => ⟨((hw.fun_inv h0).const_mul _).const_add _, by simp [h, h0]⟩⟩

/-- `c x^n` varies for `c ≠ 0` and `n ≠ 0`. -/
theorem deriv_monomial (E : Ext ℂ) {c n t : ℂ} (h : (PowerExt.complexWith E).powDefined t n) (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ w' : ℂ, HasDerivAt (fun v => c * (PowerExt.complexWith E).pow v n) w' t ∧ w' ≠ 0 := by
  have L := Laws.complexWith E
  have h1 := L.deriv_pow (p := n) (hasDerivAt_id' t) (.inr h)
  have h2 : (PowerExt.complexWith E).powDefined t (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) h
  exact ⟨_, h1.const_mul c, by simp [hc, hn, L.alg.ne_zero _ _ h2]⟩

/-- `1 - i c` is off the cut if `c²` is a real number greater than `-1`. -/
theorem one_sub_I_mem {E : Ext ℂ} {c : ℂ} (h : (Interp.complex.withExt E).lt 0 (1 + c ^ 2)) :
    1 + -1 * Complex.I * c ∈ Complex.slitPlane := by
  have h1 : (1 + c ^ 2).im = 0 := by simpa using h.2.1
  have h2 : 0 < (1 + c ^ 2).re := by simpa using h.2.2
  simp only [Complex.add_im, Complex.add_re, Complex.one_im, Complex.one_re, sq, Complex.mul_im, Complex.mul_re] at h1 h2
  by_cases h3 : c.re = 0
  · refine .inl ?_
    have h4 : (1 + -1 * Complex.I * c).re = 1 + c.im := by simp
    rw [h4]
    rw [h3] at h2
    nlinarith
  · refine .inr ?_
    have h4 : (1 + -1 * Complex.I * c).im = -c.re := by simp
    rw [h4]
    exact neg_ne_zero.2 h3

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule45.heads, Heads.imaginaryUnit])
    (by simp [rule45.heads]) (fun E hE => cutThin_or fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule45.heads) (by simp [rule45.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rule45] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨hA, x0⟩ := hv
      simp [hi, hi', c0]
    refine .inl ⟨[.ne (.var "c") (.int 0)], by simp [CondF, DefinedF, evalF, c0],
      cutThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rule45] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hA, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "c" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "c"), c0⟩
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi'], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule45] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : 1 + -1 * Complex.I * env "c" * env "x" = 1 + -1 * Complex.I * (env "c" * env "x") := by ring
    have a2 : 1 + Complex.I * env "c" * env "x" = 1 + Complex.I * (env "c" * env "x") := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', x0] using g1, by simpa [hi', x0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule46.heads, Heads.imaginaryUnit])
    (by simp [rule46.heads]) (fun E hE => cutThin_or fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule46.heads) (by simp [rule46.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rule46] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨w0, hA⟩, x0⟩ := hv
      exact absurd (by rw [c0, zero_mul]) w0
    refine .inl ⟨[.ne (.var "c") (.int 0)], by simp [CondF, DefinedF, evalF, c0],
      cutThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rule46] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨w0, hA⟩, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "c" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "c"), c0⟩
    have h3 := (deriv_one_sub_I h1 h2).2 w0
    exact ⟨_, by simp [hi', w0], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule46] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', x0, w0] using g1, by simpa [hi', x0, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule140_v2fractional_complex : CRule.HoldsFX rule140.heads rule140 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule140.heads, Heads.imaginaryUnit])
    (by simp [rule140.heads]) (fun E hE => cutThin_or fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule140.heads) (by simp [rule140.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "a" = 0
    · refine .inr fun v hv => ?_
      simp only [rule140] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨hA, x0⟩ := hv
      simp [hi, hi', c0]
    refine .inl ⟨[.ne (.var "a") (.int 0)], by simp [CondF, DefinedF, evalF, c0],
      cutThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rule140] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hA, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "a" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "a"), c0⟩
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi'], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule140] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" * env "x" = 1 + -1 * Complex.I * (env "a" * env "x") := by ring
    have a2 : 1 + Complex.I * env "a" * env "x" = 1 + Complex.I * (env "a" * env "x") := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', x0] using g1, by simpa [hi', x0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule141_v2fractional_complex : CRule.HoldsFX rule141.heads rule141 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule141.heads, Heads.imaginaryUnit])
    (by simp [rule141.heads]) (fun E hE => cutThin_or fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule141.heads) (by simp [rule141.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "a" = 0
    · refine .inr fun v hv => ?_
      simp only [rule141] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨w0, hA⟩, x0⟩ := hv
      exact absurd (by rw [c0, zero_mul]) w0
    refine .inl ⟨[.ne (.var "a") (.int 0)], by simp [CondF, DefinedF, evalF, c0],
      cutThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rule141] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨w0, hA⟩, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "a" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "a"), c0⟩
    have h3 := (deriv_one_sub_I h1 h2).2 w0
    exact ⟨_, by simp [hi', w0], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule141] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', x0, w0] using g1, by simpa [hi', x0, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule142_v2fractional_complex : CRule.HoldsFX rule142.heads rule142 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule142.heads, Heads.imaginaryUnit])
    (by simp [rule142.heads]) (fun E hE => cutThin_or fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule142.heads) (by simp [rule142.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rule142] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hv
      simp [hi, hi', c0, hx]
    by_cases n0 : env "n" = 0
    · refine .inr fun v hv => ?_
      have L := Laws.complexWith E
      simp only [rule142] at hc hv ⊢
      read_rule at hc hv ⊢
      obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hv
      have h1 : (PowerExt.complexWith E).pow v (env "n") = 1 := by
        have := L.pow.pow_int v 0
        simpa [n0] using this
      have h2 := one_sub_I_mem (E := E) (c := env "c") (by simpa using (hc.resolve_left (not_not.2 n0)))
      refine ⟨by simp [hi', hx], ?_⟩
      simp only [hi, h1]
      simpa using h2
    refine .inl ⟨[.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, c0, n0],
      cutThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rule142] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hv
    obtain ⟨c0, n0⟩ := hc
    obtain ⟨w', h1, h2⟩ := deriv_monomial E (t := v) hx c0 n0
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule142] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : 1 + -1 * Complex.I * env "c" * (PowerExt.complexWith E).pow (env "x") (env "n") = 1 + -1 * Complex.I * (env "c" * (PowerExt.complexWith E).pow (env "x") (env "n")) := by ring
    have a2 : 1 + Complex.I * env "c" * (PowerExt.complexWith E).pow (env "x") (env "n") = 1 + Complex.I * (env "c" * (PowerExt.complexWith E).pow (env "x") (env "n")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', x0, hx, hl] using g1, by simpa [hi', x0, hx, hl] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule143_v2fractional_complex : CRule.HoldsFX rule143.heads rule143 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule143.heads, Heads.imaginaryUnit])
    (by simp [rule143.heads]) (fun E hE => cutThin_or fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule143.heads) (by simp [rule143.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rule143] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hv
      exact absurd (by rw [c0, zero_mul]) w0
    by_cases n0 : env "n" = 0
    · refine .inr fun v hv => ?_
      have L := Laws.complexWith E
      simp only [rule143] at hc hv ⊢
      read_rule at hc hv ⊢
      obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hv
      have h1 : (PowerExt.complexWith E).pow v (env "n") = 1 := by
        have := L.pow.pow_int v 0
        simpa [n0] using this
      have h2 := one_sub_I_mem (E := E) (c := (env "c")⁻¹) (by simpa using (hc.resolve_left (not_not.2 n0)).2)
      refine ⟨by simp [hi', hx, c0, L.alg.ne_zero _ _ hx], ?_⟩
      simp only [hi, h1]
      simpa using h2
    refine .inl ⟨[.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)], by simp [CondF, DefinedF, evalF, c0, n0],
      cutThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rule143] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hv
    obtain ⟨c0, n0⟩ := hc
    obtain ⟨w', h1, h2⟩ := deriv_monomial E (t := v) hx c0 n0
    have h3 := (deriv_one_sub_I h1 h2).2 w0
    exact ⟨_, by simp [hi', w0, hx], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule143] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', x0, hx, hl, w0] using g1, by simpa [hi', x0, hx, hl, w0] using g2, by rw [e]; ring⟩

end OSR.Rubi.S5_3_4
