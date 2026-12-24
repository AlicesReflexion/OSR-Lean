module

public import OSR.Rubi.C5.S5_3_5.Stated2
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.CutResultSeveral

@[expose] public section

/-!
# Rubi section 5.3.5: the arctangent as two logarithms, over ℂ
-/

namespace OSR.Rubi.S5_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule13.heads, Heads.imaginaryUnit])
    (by simp [rule13.heads]) (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule13.heads) (by simp [rule13.heads]) hE
      refine (cutThin_arctan_or fun env hc => ?_).2 hi hi'
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rule13] at hc ht
        read_rule at hc ht ⊢
        have h2 := hc.resolve_left (not_not.2 b0)
        rw [b0]
        simp only [zero_mul, add_zero]
        exact h2
      · refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [CondF, DefinedF, evalF, b0], fun env hc t ht => ?_⟩
        simp only [rule13] at ht
        read_rule at hc ht ⊢
        have h1 := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
        exact ⟨_, h1, by simpa using hc⟩) fun E hi hi' env ht hcut => by
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule13] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : ∀ s : ℂ, 1 + -1 * s * env "a" + -1 * s * env "b" * env "x" = 1 + -1 * s * (env "a" + env "b" * env "x") := fun s => by ring
    have a2 : ∀ s : ℂ, 1 + s * env "a" + s * env "b" * env "x" = 1 + s * (env "a" + env "b" * env "x") := fun s => by ring
    simp only [a1, a2]
    exact ⟨by tauto, by tauto, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_halfDifference (by decide) (by decide) rfl rfl (by simp [Supported, rule14.heads, Heads.imaginaryUnit])
    (by simp [rule14.heads]) (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule14.heads) (by simp [rule14.heads]) hE
      refine (cutThin_arctan_or fun env hc => ?_).2 hi hi'
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rule14] at hc ht
        read_rule at hc ht ⊢
        have w0 := ht.1.1
        have h2 := hc.resolve_left (not_not.2 b0)
        rw [b0] at w0 ⊢
        simp only [zero_mul, add_zero] at w0 ⊢
        exact ⟨w0, by simpa [inv_pow] using h2.2⟩
      · refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [CondF, DefinedF, evalF, b0], fun env hc t ht => ?_⟩
        simp only [rule14] at ht
        read_rule at hc ht ⊢
        have w0 := ht.1.1
        have h1 := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).fun_inv w0
        exact ⟨_, w0, h1, div_ne_zero (by simpa using hc) (pow_ne_zero _ w0)⟩) fun E hi hi' env ht hcut => by
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule14] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have a1 : ∀ s : ℂ, (-1 * s + env "a" + env "b" * env "x") * (env "a" + env "b" * env "x")⁻¹ = 1 + -1 * s * (env "a" + env "b" * env "x")⁻¹ := fun s => by
      field_simp
      ring
    have a2 : ∀ s : ℂ, (s + env "a" + env "b" * env "x") * (env "a" + env "b" * env "x")⁻¹ = 1 + s * (env "a" + env "b" * env "x")⁻¹ := fun s => by
      field_simp
      ring
    simp only [a1, a2]
    exact ⟨by tauto, by tauto, by rw [e]; ring⟩

end OSR.Rubi.S5_3_5
