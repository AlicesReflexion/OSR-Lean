module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_4.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.HeadFree

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_4

/-! Substitutions with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule99_nondegenerate_v2fractional_real : CRule.HoldsFX rule99_nondegenerate.heads rule99_nondegenerate .real :=
  ⟨by simp [Supported, rule99_nondegenerate.heads, rule99.heads], fun E _ => antiderivSubstHoldsF_withExt E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (antiderivSubstHoldsF_const (by decide) fun env H₀ => by
      have hn : env "n2" = 2 * env "n" := by
        simpa [CondF, evalF, DefinedF] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      have hu1 : env "u1" ≠ 0 := value_ne_zero (e := .var "u1") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hv1 : env "v1" ≠ 0 := value_ne_zero (e := .var "v1") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hq : env "u0" * env "v1" = env "u1" * env "v0" := by
        simpa [CondF, evalF, DefinedF] using (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
      have h₀ : CondF Interp.real PowerExt.real env (.or (.int (.var "m")) (.gt (.app2 .mul (.var
        "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))) := (H₀ _ (List.mem_of_getElem? (i := 12)
        rfl))
      have hr : (∃ k : ℤ, env "m" = k) ∨ 0 < env "u1" * (env "v1")⁻¹ :=
        h₀.imp (fun h => RealRule.int (e := .var "m") h) fun h => by
          simpa [CondF, evalF, DefinedF, Interp.real, RealRule.pow_eq, Real.rpow_neg_one, hv1] using h
      refine ⟨(env "u1" * (env "v1")⁻¹) ^ env "m" * (env "v1")⁻¹, fun v => env "v0" + env "v1" * v,
        fun v hF => ?_⟩
      dsimp only [rule99_nondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.def_var, RealRule.def_int, RealRule.def_bin,
        RealRule.def_inv, RealRule.def_sq, RealRule.def_nat, RealRule.def_quarter, RealRule.def_root,
        RealRule.def_funs, RealRule.def_ratios, RealRule.def_pow, evalF, RealRule.casts,
        RealRule.pow_eq, RealRule.evals, RealRule.eval_ratios, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have eu : env "u0" + env "u1" * v = env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * v) := by
        field_simp
        linear_combination hq
      have hR : env "u1" * (env "v1")⁻¹ ≠ 0 := mul_ne_zero hu1 (inv_ne_zero hv1)
      have hD : HasStrictDerivAt (fun w => env "v0" + env "v1" * w) (env "v1") v := by
        simpa using ((hasStrictDerivAt_id v).const_mul (env "v1")).const_add (env "v0")
      rw [eu] at hF
      have k₁ : 0 < env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * v) ∨ env "u1" * (env "v1")⁻¹ *
        (env "v0" + env "v1" * v) ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
        casesm* _ ∧ _
        assumption
      have k₂ : 0 < env "v0" + env "v1" * v ∨ env "v0" + env "v1" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        hr.elim (fun h => .inr ⟨right_ne_zero_of_mul (k₁.elim (fun h => h.ne') fun h => h.1), h⟩)
          fun h => k₁.imp (mul_pos_iff_of_pos_left h).1 fun h' => ⟨right_ne_zero_of_mul h'.1, h'.2⟩
      have k₃ := (RealRule.mul_rpow (RealRule.defined_of hr hR) k₂).2
      have k₄ := RealRule.rpow_ne hr hR
      have k₅ : (env "v0" + env "v1" * v) ^ env "m" ≠ 0 := by
        rcases k₂ with h | ⟨h, h'⟩
        · exact (Real.rpow_pos_of_pos h _).ne'
        · exact RealRule.rpow_ne (.inl h') h
      simp only [hn] at hF ⊢
      refine ⟨fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), _, hD, hv1, ?_⟩
      · rw [hx, hE "u0" (by decide) (by decide), hE "u1" (by decide) (by decide), hE "v0" (by decide)
        (by decide), hE "v1" (by decide) (by decide), hE "m" (by decide) (by decide), eu]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              positivity | (change _ ≠ _; positivity), ?_⟩
        rw [k₃]
        generalize (env "v0" + env "v1" * v) ^ env "m" = V at *
        field_simp
      · rw [eu, k₃]
        linear_combination -((env "u1" * (env "v1")⁻¹) ^ env "m" * (env "v0" + env "v1" * v) ^ env "m"
          * (env "d" + env "e" * (env "v0" + env "v1" * v) ^ env "n") ^ env "q" * (env "a" + env "c" *
          (env "v0" + env "v1" * v) ^ (2 * env "n")) ^ env "p") * inv_mul_cancel₀ hv1)⟩

end

end OSR.Rubi.S1_2_3_4
