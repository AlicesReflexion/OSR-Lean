module

public import OSR.Rubi.C5.S5_3_1.Stated2
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.CutResultSeveral

@[expose] public section

/-!
# Rubi section 5.3.1: the arctangent as two logarithms, over ℂ
-/

namespace OSR.Rubi.S5_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule3_v2fractional_complex : CRule.HoldsFX rule3.heads rule3 .complex :=
  holdsFX_offCut_rewrite (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [Supported, rule3.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
      exact (cutThin_arctan_monomial (fun env hc => by
        simp only [rule3] at hc
        read_rule at hc
        exact hc) fun env t ht => by
        simp only [rule3] at ht
        read_rule at ht
        exact ht.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule3.heads) (by simp [rule3.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule3] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hx, hA⟩, hP⟩ := ht
    have a0 : ∀ s : ℂ, s * env "c" * (PowerExt.complexWith E).pow (env "x") (env "n") = s * (env "c" * (PowerExt.complexWith E).pow (env "x") (env "n")) := fun s => by ring
    simp only [a0]
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have b1 : ∀ l₁ l₂ : ℂ, env "a" + Complex.I * env "b" * l₁ * 2⁻¹ + -1 * Complex.I * env "b" * l₂ * 2⁻¹ =
        env "a" + env "b" * (Complex.I * 2⁻¹ * l₁ - Complex.I * 2⁻¹ * l₂) := fun l₁ l₂ => by ring
    simp only [b1, ← e]
    exact ⟨by tauto, trivial⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut_rewrite (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [Supported, rule4.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
      exact (cutThin_arccot_monomial (fun env hc => by
        simp only [rule4] at hc
        read_rule at hc
        exact hc.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
        simp only [rule4] at ht
        read_rule at ht
        exact ht.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule4.heads) (by simp [rule4.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule4] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
    have h1 := (Laws.complexWith E).alg.mul_int (env "x") (env "n") (-1) hx
    rw [show env "n" * ((-1 : ℤ) : ℂ) = -1 * env "n" by push_cast; ring, zpow_neg_one] at h1
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul w0
    have a0 : ∀ s : ℂ, s * ((PowerExt.complexWith E).pow (env "x") (env "n"))⁻¹ * (env "c")⁻¹ = s * (env "c" * (PowerExt.complexWith E).pow (env "x") (env "n"))⁻¹ := fun s => by rw [mul_inv]; ring
    simp only [h1.2, a0]
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have b1 : ∀ l₁ l₂ : ℂ, env "a" + Complex.I * env "b" * l₁ * 2⁻¹ + -1 * Complex.I * env "b" * l₂ * 2⁻¹ =
        env "a" + env "b" * (Complex.I * 2⁻¹ * l₁ - Complex.I * 2⁻¹ * l₂) := fun l₁ l₂ => by ring
    simp only [b1, ← e]
    exact ⟨by tauto, trivial⟩

end OSR.Rubi.S5_3_1
