module

public import OSR.Rubi.C7.S7_2_3.Proofs

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.3: proofs for every exponent -/

namespace OSR.Rubi.S7_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_fractional_real : CRule.HoldsF rule20 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq₁ : (env "e1") = (env "c") * (env "d1") := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hq₂ := (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    simp [CondF, evalF, DefinedF] at hq₂
    have hb : (env "b") ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i :=
        9) rfl))
    have hc : (env "c") ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i :=
        10) rfl))
    refine ⟨((env "b") * (env "c"))⁻¹ * ((env "d1") ^ (env "p") * (-(env "d2")) ^ (env "p")),
        fun v => (env "a") + (env "b") * Real.arcosh ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rule20] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨k₁, k₃⟩, k₂, k₄⟩ := hF₀
    have w₁ := RealRule.above hc (hF.mono fun w h => h.2.1)
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := by nlinarith
    have u₁ : 0 < 1 + (env "c") * v := by linarith
    have u₂ : 0 < -1 + (env "c") * v := by linarith
    have e : (((env "c") * v) ^ 2 - 1) ^ (env "p") = (1 + (env "c") * v) ^ (env "p") * (-1 +
        (env "c") * v) ^ (env "p") := by
      rw [← Real.mul_rpow u₁.le u₂.le]
      ring_nf
    have e₁ : (env "d1") + (env "e1") * v = (env "d1") * (1 + (env "c") * v) := by rw [hq₁]; ring
    have e₃ : (env "d2") + (env "e2") * v = -(env "d2") * (-1 + (env "c") * v) := by rw [hq₂]; ring
    have e₂ : -1 * (env "a") * ((env "b"))⁻¹ + ((env "a") + (env "b") * Real.arcosh
        ((env "c") * v)) * ((env "b"))⁻¹ = Real.arcosh ((env "c") * v) := by
      field_simp
      ring
    rw [e₁] at k₁
    rw [e₃] at k₃
    have p₁ : (∃ k : ℤ, (env "p") = k) ∨ 0 < (env "d1") :=
      k₁.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right u₁).1 h
    have p₂ : (∃ k : ℤ, (env "p") = k) ∨ 0 < -(env "d2") :=
      k₃.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right u₂).1 h
    rw [e₁, e₃, e₂, RealRule.mul_base p₁ u₁, RealRule.mul_base p₂ u₂, Real.sinh_arcosh w₁.le,
      RealRule.sqrt_rpow hu, e]
    have s := Real.sqrt_pos.2 hu
    have q₁ := Real.rpow_pos_of_pos u₁ (env "p")
    have q₂ := Real.rpow_pos_of_pos u₂ (env "p")
    refine ⟨w₁.le, fun E hE hx => ?_, ⟨k₄, ⟨hb, hb⟩, .inl s⟩, _,
      (((Real.hasStrictDerivAt_arcosh w₁).comp v ((hasStrictDerivAt_id v).const_mul
        (env "c"))).const_mul (env "b")).const_add (env "a"), ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d1" (by decide)
        (by decide), hE "d2" (by decide) (by decide), hE "e1" (by decide) (by decide), hE "e2"
        (by decide) (by decide), hE "p" (by decide) (by decide), e₁, e₃,
        RealRule.mul_base p₁ u₁, RealRule.mul_base p₂ u₂]
      exact ⟨⟨⟨mul_ne_zero hb hc, k₁, .inl u₁, q₁.ne'⟩, k₃, .inl u₂, q₂.ne'⟩, by
        generalize (1 + (env "c") * v) ^ (env "p") = Q at q₁ ⊢
        generalize (-1 + (env "c") * v) ^ (env "p") = Q' at q₂ ⊢
        field_simp⟩
    · simp [hb, hc, s.ne']
    · generalize (1 + (env "c") * v) ^ (env "p") = Q at q₁ ⊢
      generalize (-1 + (env "c") * v) ^ (env "p") = Q' at q₂ ⊢
      generalize √(((env "c") * v) ^ 2 - 1) = S at s ⊢
      generalize ((env "a") + (env "b") * Real.arcosh ((env "c") * v)) ^ (env "n") = T
      field_simp

end OSR.Rubi.S7_2_3
