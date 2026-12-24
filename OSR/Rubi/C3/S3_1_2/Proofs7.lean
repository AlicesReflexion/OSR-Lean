module

public import OSR.Rubi.C3.S3_1_2.Stated
public import OSR.Toolkit.LogarithmWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: the substitution `y = ln(c x ^ n)` -/

namespace OSR.Rubi.S3_1_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 3.1.2 #2, where the logarithm is differentiable. -/
theorem rule2_holdsF (K : PowerCalc I P) (L : LogCalc I) :
    AntiderivSubstHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals rule2.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule2, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hb, hc, hn⟩ := hcs
  have hp := hF.mono fun v h => h.1.1.1
  have hl := hF.mono fun v h => h.1.1.2
  have ht := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨fun _ => (b * n)⁻¹, _, _, ((strict_ln_pow K L hp hl).const_mul b).const_add a, by simp [hb, hn, ht],
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ⟨⟨h.1.1, rfl⟩, h.1.2, .inl ⟨hb, hn⟩, rfl⟩⟩
  field_simp


theorem rule2_v2fractional_real : rule2.HoldsFX rule2.heads .real :=
  ⟨by simp [Supported, rule2.heads], fun E _ => rule2_holdsF (PowerCalc.realWith E)
    (LogCalc.realWith E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule2_v2fractional_complex : rule2.HoldsFX rule2.heads .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule2.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule2_holdsF (Laws.offLog E).pow (LogCalc.offLog E)

/-- RUBI 3.1.2 #10, where the logarithm is differentiable. -/
theorem rule10_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I)
    (hE : ∀ u, I.lnDefined u → HasExp I P u) :
    AntiderivSubstHoldsF I P "x" rule10.conditions rule10.body rule10.result rule10.integrals rule10.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule10, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d, env "m" = m at *
  obtain ⟨hc, hn⟩ := hcs
  have hp := hF.mono fun v h => h.2.1.1
  have hl := hF.mono fun v h => h.2.1.2
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0.2.1.1
  have hdt := K.ne_zero _ _ h0.1
  have hd := left_ne_zero_of_mul hdt
  have hX := fun v (h : I.lnDefined (c * P.pow v n)) => (hE _ h).2 ((m + 1) * n⁻¹)
  have hW : HasDerivAt (fun v => P.pow (d * v) (m + 1)) ((m + 1) * P.pow (d * t) (m + 1) * t⁻¹) t :=
    (deriv_pow_comp K ((hasDerivAt_id' t).const_mul d) (K.defined_add_one h0.1)).congr_deriv (by
      field_simp)
  refine ⟨_, _, _, strict_ln_pow K L hp hl, by simp [hn, ht],
    deriv_weight K A (d * n) hW (deriv_mul_pow K c h0.2.1.1) (hX t h0.2.1.2).1
      (inv_mul_cancel_right₀ hn _), ?_, hF.mono fun v h => ⟨⟨h.2.1, rfl⟩, ⟨.inl hn, h.2.2⟩,
        ⟨K.defined_add_one h.1, ⟨h.2.1.1, .inl hn, (hX v h.2.1.2).1⟩,
          .inl ⟨⟨hd, hn⟩, A.ne_zero _ _ (hX v h.2.1.2).1⟩⟩, rfl⟩⟩
  have h1 := A.ne_zero _ _ (hX t h0.2.1.2).1
  rw [mul_comm ((m + 1) * n⁻¹) (I.ln _), ← (hX t h0.2.1.2).2, K.pow_add_one m hdt]
  generalize P.pow (c * P.pow t n) ((m + 1) * n⁻¹) = r at h1 ⊢
  field_simp


theorem rule10_v2fractional_real : rule10.HoldsFX rule10.heads .real :=
  ⟨by simp [Supported, rule10.heads], fun E _ => rule10_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (LogCalc.realWith E) (hasExp_of_ln_real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule10_v2fractional_complex : rule10.HoldsFX rule10.heads .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule10.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule10_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E) (hasExp_of_ln_offLog E)

end OSR.Rubi.S3_1_2
