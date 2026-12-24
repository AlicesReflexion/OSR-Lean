module

public import OSR.Rubi.C7.S7_2_6.Proofs1

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: proofs for every exponent -/

namespace OSR.Rubi.S7_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_fractional_real : CRule.HoldsF rule17 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hn : ∃ k : ℤ, (env "n") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have ha : (env "a") ≠ 0 := value_ne_zero (e := .var "a") (H₀ _ (List.mem_of_getElem? (i :=
        2) rfl))
    have hp : (env "p") ≠ 0 := value_ne_zero (e := .var "p") (H₀ _ (List.mem_of_getElem? (i :=
        3) rfl))
    refine ⟨((env "p"))⁻¹, fun v => Real.arcosh ((env "a") * v ^ (env "p")), fun v hF => ?_⟩
    dsimp only [rule17] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, hv⟩ := hF₀
    have h₀ : Real.arcosh ((env "a") * v ^ (env "p")) ≠ 0 := k₃.elim (fun h => h.ne') fun h => h.1
    have w₁ : 1 < (env "a") * v ^ (env "p") :=
      lt_of_le_of_ne k₂ fun h => h₀ ((Real.arcosh_eq_zero_iff k₂).2 h.symm)
    have hu : 0 < ((env "a") * v ^ (env "p")) ^ 2 - 1 := by nlinarith
    have s := Real.sqrt_pos.2 hu
    have hz : v ^ (env "p") ≠ 0 := right_ne_zero_of_mul (zero_lt_one.trans w₁).ne'
    have hd := (Real.hasStrictDerivAt_arcosh w₁).comp v
      ((Real.hasStrictDerivAt_rpow_const_of_ne hv (env "p")).const_mul (env "a"))
    refine ⟨⟨k₁, k₂⟩, fun E hE hx => ?_, ⟨k₃, trivial, trivial⟩, _, hd, ?_, ?_⟩
    · rw [hE "p" (by decide) (by decide)]
      exact ⟨hp, rfl⟩
    · rw [Real.rpow_sub_one hv]
      exact mul_ne_zero (inv_ne_zero s.ne') (mul_ne_zero ha (mul_ne_zero hp (div_ne_zero hz hv)))
    · rw [show Interp.real.fn .tanh = Real.tanh from rfl, Real.tanh_arcosh k₂, Real.rpow_sub_one hv]
      generalize Real.arcosh ((env "a") * v ^ (env "p")) ^ (env "n") = T
      generalize √(((env "a") * v ^ (env "p")) ^ 2 - 1) = S at s ⊢
      generalize v ^ (env "p") = Z at hz ⊢
      field_simp

end OSR.Rubi.S7_2_6
