module

public import OSR.Rubi.C5.S5_3_2.Stated2
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.CutResultSeveral

@[expose] public section

/-!
# Rubi section 5.3.2: the arctangent as two logarithms, over ℂ
-/

namespace OSR.Rubi.S5_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of `ln x` and the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule1_v2fractional_complex : CRule.HoldsFX rule1.heads rule1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule1.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule1.heads) (by simp [rule1.heads]) hE
      refine cutThin_cons_of_deriv ((cutThin_arctan_or fun env _ => ?_).2 hi hi') ?_
      · by_cases c0 : env "c" = 0
        · refine .inr fun t _ => ?_
          read_rule
          simp only [c0, zero_mul]
          exact ⟨by simp, by simp, by simp⟩
        refine .inl ⟨[.ne (.var "c") (.int 0)], by simp [CondF, DefinedF, evalF, c0], fun env hc t ht => ?_⟩
        simp only [rule1] at ht
        read_rule at hc ht ⊢
        have h1 := (hasDerivAt_id' t).const_mul (env "c")
        exact ⟨_, h1, by simpa using hc⟩
      · refine fun env _ t _ => ⟨fun _ => 1, .of_forall fun v => ?_⟩
        read_rule
        exact ⟨hasDerivAt_id' v, one_ne_zero⟩) fun E hE env _ t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule1.heads) (by simp [rule1.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at ht hcut
    simp only [SeveralAt, rule1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut.2
    have a1 : ∀ s : ℂ, s * env "c" * t = s * (env "c" * t) := fun s => by ring
    simp only [a1]
    refine ⟨fun v => env "a" * Complex.log v, fun n => if n = "I1" then Complex.I * env "b" * 2⁻¹ else -1 * Complex.I * env "b" * 2⁻¹, _,
      fun v z => ?_, (Complex.hasStrictDerivAt_log hcut.1).hasDerivAt.const_mul _, ?_, ?_, ?_⟩
    · simp
      ring_nf
      rfl
    · tauto
    · tauto
    · simp only [e]
      simp
      ring

/-- Off the branch cut of `ln x` and the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule2_v2fractional_complex : CRule.HoldsFX rule2.heads rule2 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule2.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule2.heads) (by simp [rule2.heads]) hE
      refine cutThin_cons_of_deriv ((cutThin_arctan_or fun env _ => .inl ⟨[], by simp, fun env _ t ht => ?_⟩).2 hi hi') ?_
      · simp only [rule2] at ht
        read_rule at ht ⊢
        have w0 := ht.1.1
        have h1 := (((hasDerivAt_id' t).const_mul (env "c")).fun_inv w0)
        exact ⟨_, w0, h1, div_ne_zero (by simpa using left_ne_zero_of_mul w0) (pow_ne_zero _ w0)⟩
      · refine fun env _ t _ => ⟨fun _ => 1, .of_forall fun v => ?_⟩
        read_rule
        exact ⟨hasDerivAt_id' v, one_ne_zero⟩) fun E hE env _ t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule2.heads) (by simp [rule2.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rule2, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at ht hcut
    simp only [SeveralAt, rule2, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut.2
    refine ⟨fun v => env "a" * Complex.log v, fun n => if n = "I1" then Complex.I * env "b" * 2⁻¹ else -1 * Complex.I * env "b" * 2⁻¹, _,
      fun v z => ?_, (Complex.hasStrictDerivAt_log hcut.1).hasDerivAt.const_mul _, ?_, ?_, ?_⟩
    · simp
      ring_nf
      rfl
    · have c0 := left_ne_zero_of_mul w0; tauto
    · tauto
    · simp only [e]
      simp
      ring

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  holdsFX_offCut_rewrite (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [Supported, rule11.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule11.heads) (by simp [rule11.heads]) hE
      exact (cutThin_arctan_monomial (fun env hc => by
        simp only [rule11] at hc
        read_rule at hc
        exact hc) fun env t ht => by
        simp only [rule11] at ht
        read_rule at ht
        exact ht.2.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule11.heads) (by simp [rule11.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule11] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, ⟨hx, hA⟩, hP⟩ := ht
    have a0 : ∀ s : ℂ, s * env "c" * (PowerExt.complexWith E).pow (env "x") (env "n") = s * (env "c" * (PowerExt.complexWith E).pow (env "x") (env "n")) := fun s => by ring
    simp only [a0]
    obtain ⟨g1, g2, e⟩ := arctan_split hA hcut
    have b1 : ∀ l₁ l₂ : ℂ, env "a" + Complex.I * env "b" * l₁ * 2⁻¹ + -1 * Complex.I * env "b" * l₂ * 2⁻¹ =
        env "a" + env "b" * (Complex.I * 2⁻¹ * l₁ - Complex.I * 2⁻¹ * l₂) := fun l₁ l₂ => by ring
    simp only [b1, ← e]
    exact ⟨by tauto, trivial⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rule12_v2fractional_complex : CRule.HoldsFX rule12.heads rule12 .complex :=
  holdsFX_offCut_rewrite (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [Supported, rule12.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule12.heads) (by simp [rule12.heads]) hE
      exact (cutThin_arccot_monomial (fun env hc => by
        simp only [rule12] at hc
        read_rule at hc
        exact hc.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
        simp only [rule12] at ht
        read_rule at ht
        exact ht.2.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rule12.heads) (by simp [rule12.heads]) hE
    replace hi : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rule12] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, ⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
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

end OSR.Rubi.S5_3_2
