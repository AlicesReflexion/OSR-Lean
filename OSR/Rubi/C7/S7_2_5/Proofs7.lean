module

public import OSR.Rubi.C7.S7_2_5.Proofs1
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs for every exponent -/

namespace OSR.Rubi.S7_2_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule20_fractional_real : CRule.HoldsF rule20 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq₁ := (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    simp [CondF, evalF, DefinedF] at hq₁
    have hq₂ := (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    simp [CondF, evalF, DefinedF] at hq₂
    have hm : ∃ k : ℤ, (env "m") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    have hd₁ := (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    simp [CondF, evalF, DefinedF, Interp.real] at hd₁
    have hd₂ := (H₀ _ (List.mem_of_getElem? (i := 4) rfl))
    simp [CondF, evalF, DefinedF, Interp.real] at hd₂
    refine ⟨((env "c") ^ ((env "m") + 1) * √(-(env "d1") * (env "d2")))⁻¹, fun v => Real.arcosh
        ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rule20] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_root,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨k₁, k₂, k₄⟩, ⟨k₃, k₅⟩, k₆⟩ := hF₀
    have hc : (env "c") ≠ 0 := fun h => by rw [h, zero_mul] at k₂; linarith
    have w₁ := RealRule.above hc (hF.mono fun w h => h.1.2.1)
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := by nlinarith
    have u₁ : 0 < 1 + (env "c") * v := by linarith
    have u₂ : 0 < -1 + (env "c") * v := by linarith
    have hd : 0 < -(env "d1") * (env "d2") := by nlinarith
    have e : √((env "d1") + (env "e1") * v) * √((env "d2") + (env "e2") * v) = √(-(env "d1") *
        (env "d2")) * √(((env "c") * v) ^ 2 - 1) := by
      rw [← Real.sqrt_mul k₃, ← Real.sqrt_mul hd.le]
      congr 1
      rw [show (env "e1") = (env "c") * (env "d1") by
          linarith, show (env "e2") = -((env "c") * (env "d2")) by linarith]
      ring
    have e₁ : (env "c") * (env "f") + (env "g") * ((env "c") * v) = (env "c") * ((env "f") +
        (env "g") * v) := by ring
    have hf : (env "f") + (env "g") * v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    rw [e, Real.cosh_arcosh w₁.le, e₁, RealRule.mul_int hm, Real.rpow_add_one hc]
    have s := Real.sqrt_pos.2 hu
    have s₁ := Real.sqrt_pos.2 hd
    have r := RealRule.rpow_ne (.inl hm) hc
    refine ⟨w₁.le, fun E hE hx => ?_, ⟨k₄, .inr ⟨mul_ne_zero hc hf, hm⟩⟩, _,
      (Real.hasStrictDerivAt_arcosh w₁).comp v ((hasStrictDerivAt_id v).const_mul (env "c")), ?_,
          ?_⟩
    · rw [hE "c" (by decide) (by decide), hE "d1" (by decide) (by decide), hE "d2" (by decide)
        (by decide), hE "m" (by decide) (by decide), neg_one_mul, Real.rpow_add_one hc]
      exact ⟨⟨⟨.inr ⟨hc, hm.imp' (· + 1) fun k h => by push_cast; rw [h]⟩, hd.le⟩,
        mul_ne_zero (mul_ne_zero r hc) s₁.ne'⟩, rfl⟩
    · simp [hc, s.ne']
    · generalize √(((env "c") * v) ^ 2 - 1) = S at s ⊢
      generalize √(-(env "d1") * (env "d2")) = S' at s₁ ⊢
      generalize ((env "a") + (env "b") * Real.arcosh ((env "c") * v)) ^ (env "n") = T
      field_simp

end OSR.Rubi.S7_2_5
