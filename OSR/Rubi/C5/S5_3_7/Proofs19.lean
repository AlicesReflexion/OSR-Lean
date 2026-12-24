module

public import OSR.Rubi.C5.S5_3_7.Stated2
public import OSR.Rubi.C5.S5_3_7.Stated4
public import OSR.Toolkit.ArctanLogarithm
public import OSR.Toolkit.CutResultLaws

@[expose] public section

/-!
# Rubi section 5.3.7: the arctangent as two logarithms, over ℂ

`arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)`, for `w = a + b x^n`, `a + b f^(c + d x)`, their inverses, and linear `w`.  Only
the half of the cut of the arctangent where `1 - i w` is a negative real number is left out.
-/

namespace OSR.Rubi.S5_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivatives of `1 - i w` and `1 - i/w`. -/
theorem deriv_one_sub_I {w : ℂ → ℂ} {w' t : ℂ} (hw : HasDerivAt w w' t) (h : w' ≠ 0) :
    (HasDerivAt (fun v => 1 + -1 * Complex.I * w v) (-1 * Complex.I * w') t ∧ -1 * Complex.I * w' ≠ 0) ∧
      (w t ≠ 0 → HasDerivAt (fun v => 1 + -1 * Complex.I * (w v)⁻¹) (-1 * Complex.I * (-w' / w t ^ 2)) t ∧
        -1 * Complex.I * (-w' / w t ^ 2) ≠ 0) :=
  ⟨⟨(hw.const_mul _).const_add _, by simp [h]⟩, fun h0 => ⟨((hw.fun_inv h0).const_mul _).const_add _, by simp [h, h0]⟩⟩

/-- `b f^(c + d x)` varies for `f ≠ 1`. -/
theorem deriv_base_power (E : Ext ℂ) {a b c d f t : ℂ} (h : (PowerExt.complexWith E).powDefined f (c + d * t)) (hb : b ≠ 0)
    (hd : d ≠ 0) (hf : f ≠ 1) :
    HasDerivAt (fun v => a + b * (PowerExt.complexWith E).pow f (c + d * v))
        (b * ((PowerExt.complexWith E).pow f (c + d * t) * Complex.log f * d)) t ∧
      b * ((PowerExt.complexWith E).pow f (c + d * t) * Complex.log f * d) ≠ 0 := by
  have L := Laws.complexWith E
  have f0 : f ≠ 0 := L.pow.ne_zero _ _ h
  refine ⟨((chain (f := fun v => c + d * v) (L.alg.const_base f _ f0) (hasStrictDerivAt_affine c d t).hasDerivAt).const_mul
    b).const_add a, mul_ne_zero hb (mul_ne_zero (mul_ne_zero (L.alg.ne_zero _ _ h) fun h0 => hf ?_) hd)⟩
  rw [← Complex.exp_log f0, h0, Complex.exp_zero]

/-- `b x^n` varies for `n ≠ 0`. -/
theorem deriv_power (E : Ext ℂ) {a b n t : ℂ} (h : (PowerExt.complexWith E).powDefined t n) (hb : b ≠ 0) (hn : n ≠ 0) :
    ∃ w' : ℂ, HasDerivAt (fun v => a + b * (PowerExt.complexWith E).pow v n) w' t ∧ w' ≠ 0 := by
  have L := Laws.complexWith E
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ h
  have h1 := L.deriv_pow (p := n) (hasDerivAt_id' t) (.inr h)
  have h2 : (PowerExt.complexWith E).powDefined t (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) h
  exact ⟨_, (h1.const_mul b).const_add a, by simp [hb, hn, L.alg.ne_zero _ _ h2]⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule3.heads, Heads.imaginaryUnit])
    (by simp [rule3.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule3] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hx, hA⟩, x0⟩ := hv
    obtain ⟨w', h1, h2⟩ := deriv_power E (a := env "a") (t := v) hx hc.1 hc.2
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule3] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hx, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * (PowerExt.complexWith E).pow (env "x") (env "n") = 1 + -1 * Complex.I * (env "a" + env "b" * (PowerExt.complexWith E).pow (env "x") (env "n")) := by ring
    have a2 : 1 + Complex.I * env "a" + Complex.I * env "b" * (PowerExt.complexWith E).pow (env "x") (env "n") = 1 + Complex.I * (env "a" + env "b" * (PowerExt.complexWith E).pow (env "x") (env "n")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', hx, x0] using g1, by simpa [hi', hx, x0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule4.heads, Heads.imaginaryUnit])
    (by simp [rule4.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule4] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨⟨hx, w0⟩, hA⟩, x0⟩ := hv
    obtain ⟨w', h1, h2⟩ := deriv_power E (a := env "a") (t := v) hx hc.1 hc.2
    have h3 := (deriv_one_sub_I h1 h2).2 w0
    exact ⟨_, by simp [hi', hx, w0], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule4] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨⟨hx, w0⟩, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', hx, x0, w0] using g1, by simpa [hi', hx, x0, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule7.heads, Heads.imaginaryUnit])
    (by simp [rule7.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule7.heads) (by simp [rule7.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule7] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hx, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := deriv_base_power E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule7] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hx, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x") = 1 + -1 * Complex.I * (env "a" + env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    have a2 : 1 + Complex.I * env "a" + Complex.I * env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x") = 1 + Complex.I * (env "a" + env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', hx] using g1, by simpa [hi', hx] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule8.heads, Heads.imaginaryUnit])
    (by simp [rule8.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule8.heads) (by simp [rule8.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule8] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hx, w0⟩, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := deriv_base_power E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (deriv_one_sub_I h1 h2).2 w0
    exact ⟨_, by simp [hi', hx, w0], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule8] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hx, w0⟩, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', hx, w0] using g1, by simpa [hi', hx, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule9.heads, Heads.imaginaryUnit])
    (by simp [rule9.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule9.heads) (by simp [rule9.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule9] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hm, hx, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := deriv_base_power E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule9] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, hx, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x") = 1 + -1 * Complex.I * (env "a" + env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    have a2 : 1 + Complex.I * env "a" + Complex.I * env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x") = 1 + Complex.I * (env "a" + env "b" * (PowerExt.complexWith E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', hx, hm] using g1, by simpa [hi', hx, hm] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule10.heads, Heads.imaginaryUnit])
    (by simp [rule10.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule10.heads) (by simp [rule10.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule10] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hm, ⟨hx, w0⟩, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := deriv_base_power E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (deriv_one_sub_I h1 h2).2 w0
    exact ⟨_, by simp [hi', hx, w0], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule10] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, ⟨hx, w0⟩, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', hx, hm, w0] using g1, by simpa [hi', hx, hm, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rule75_v2fractional_complex : CRule.HoldsFX rule75.heads rule75 .complex := by
  refine holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule75.heads, Heads.imaginaryUnit])
    (by simp [rule75.heads]) (fun E hE => cutThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule75.heads) (by simp [rule75.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule75] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hA, hl⟩, x0⟩ := hv
    obtain ⟨h1, h2⟩ : HasDerivAt (fun v => env "v0" + env "v1" * v) (env "v1") v ∧ env "v1" ≠ 0 :=
      ⟨(hasStrictDerivAt_affine (env "v0") (env "v1") v).hasDerivAt, hc⟩
    have h3 := (deriv_one_sub_I h1 h2).1
    exact ⟨_, by simp [hi'], h3.1, h3.2⟩
  · replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule75] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hA, hl⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    exact ⟨by simpa [hi', hl, x0] using g1, by simpa [hi', hl, x0] using g2, by rw [e]; ring⟩

end OSR.Rubi.S5_3_7
