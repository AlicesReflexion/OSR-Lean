module

public import OSR.Rubi.C7.S7_2_4.Proofs2
public import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs for every exponent -/

namespace OSR.Rubi.S7_2_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule45_fractional_real : CRule.HoldsF rule45 .real :=
  antiderivSubstHoldsF_near (by decide) fun env H₀ => by
    have hq : (env "c") ^ 2 * (env "d") + (env "e") = 0 := by
      simpa [CondF, evalF, DefinedF, RealRule.pow_eq, Interp.real] using (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
    have hm : ∃ k : ℤ, (env "m") = k := RealRule.int (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    have hb : (env "b") ≠ 0 := value_ne_zero (e := .var "b") (H₀ _ (List.mem_of_getElem? (i :=
        8) rfl))
    have hc : (env "c") ≠ 0 := value_ne_zero (e := .var "c") (H₀ _ (List.mem_of_getElem? (i :=
        9) rfl))
    have hd : (env "d") ≠ 0 := value_ne_zero (e := .var "d") (H₀ _ (List.mem_of_getElem? (i :=
        5) rfl))
    refine ⟨((env "b") * (env "c") ^ ((env "m") + 1))⁻¹ * (-(env "d")) ^ (env "p"), fun v =>
        (env "a") + (env "b") * Real.arcosh ((env "c") * v), fun v hF => ?_⟩
    dsimp only [rule45] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
      RealRule.def_inv, RealRule.def_nat,
      RealRule.def_funs, RealRule.def_pow, evalF, RealRule.casts, RealRule.pow_eq, RealRule.evals,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, ne_eq
      ] at hF ⊢
    have hF₀ := hF.self_of_nhds
    obtain ⟨⟨k₁, k₃⟩, k₂, k₄⟩ := hF₀
    have hv : v ≠ 0 := k₁.elim (fun h => h.ne') fun h => h.1
    have w₁ := RealRule.above hc (hF.mono fun w h => h.2.1)
    have hu : 0 < ((env "c") * v) ^ 2 - 1 := by nlinarith
    have u₁ : 0 < 1 + (env "c") * v := by linarith
    have u₂ : 0 < -1 + (env "c") * v := by linarith
    have e : (1 + (env "c") * v) ^ (env "p") * (-1 + (env "c") * v) ^ (env "p") =
        (((env "c") * v) ^ 2 - 1) ^ (env "p") := by
      rw [← Real.mul_rpow u₁.le u₂.le]
      ring_nf
    have e₁ : (env "d") + (env "e") * v ^ 2 = -(env "d") * (((env "c") * v) ^ 2 - 1) := by
      rw [show (env "e") = -((env "c") ^ 2 * (env "d")) by linarith]
      ring
    have e₂ : -1 * (env "a") * ((env "b"))⁻¹ + ((env "a") + (env "b") * Real.arcosh
        ((env "c") * v)) * ((env "b"))⁻¹ = Real.arcosh ((env "c") * v) := by
      field_simp
      ring
    rw [e₁] at k₃
    have hp : (∃ k : ℤ, (env "p") = k) ∨ 0 < -(env "d") :=
      k₃.symm.imp (fun h => h.2) fun h => (mul_pos_iff_of_pos_right hu).1 h
    rw [e₁, e₂, RealRule.mul_base hp hu, Real.cosh_arcosh w₁.le, Real.sinh_arcosh w₁.le,
        RealRule.sqrt_rpow hu, RealRule.mul_int hm,
      Real.rpow_add_one hc]
    have s := Real.sqrt_pos.2 hu
    have q := Real.rpow_pos_of_pos hu (env "p")
    have r := RealRule.rpow_ne (.inl hm) hc
    refine ⟨w₁.le, fun E hE hx => ?_, ⟨⟨k₄, ⟨hb, hb⟩, .inr ⟨mul_ne_zero hc hv, hm⟩⟩, ⟨hb, hb⟩,
        .inl s⟩, _,
      (((Real.hasStrictDerivAt_arcosh w₁).comp v ((hasStrictDerivAt_id v).const_mul
        (env "c"))).const_mul (env "b")).const_add (env "a"), ?_, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide)
        (by decide), hE "e" (by decide) (by decide), hE "m" (by decide) (by decide), hE "p"
        (by decide) (by decide), e, e₁,
        RealRule.mul_base hp hu, Real.rpow_add_one hc]
      exact ⟨⟨⟨.inr ⟨hc, hm.imp' (· + 1) fun k h => by push_cast; rw [h]⟩, mul_ne_zero hb
          (mul_ne_zero r hc)⟩, k₃, ⟨.inl u₁, .inl u₂⟩, q.ne'⟩, by
        generalize (((env "c") * v) ^ 2 - 1) ^ (env "p") = Q at q ⊢
        field_simp⟩
    · simp [hb, hc, s.ne']
    · generalize (((env "c") * v) ^ 2 - 1) ^ (env "p") = Q at q ⊢
      generalize √(((env "c") * v) ^ 2 - 1) = S at s ⊢
      generalize ((env "a") + (env "b") * Real.arcosh ((env "c") * v)) ^ (env "n") = T
      generalize (-(env "d")) ^ (env "p") = D
      field_simp

end OSR.Rubi.S7_2_4
