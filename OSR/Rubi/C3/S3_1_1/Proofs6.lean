module

public import OSR.Rubi.C3.S3_1_1.Stated
public import OSR.Toolkit.LogarithmWeights
public import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: the substitution `y = ln(c x ^ n)` with a constant factor -/

namespace OSR.Rubi.S3_1_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- RUBI 3.1.1 #5, where the logarithm is differentiable. -/
theorem rule5_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I)
    (hE : ∀ u, I.lnDefined u → HasExp I P u) :
    AntiderivSubstHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals rule5.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule5, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨-, k, hk⟩, hc, hn⟩ := hcs
  replace hk : n⁻¹ = k := (I.toInt?_eq _ _).1 hk
  have hp := hF.mono fun v h => h.1.1
  have hl := hF.mono fun v h => h.1.2
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0.1.1
  have hq : P.powDefined c n⁻¹ := by
    rw [hk]
    exact K.int_defined c k hc
  have h1 := A.ne_zero _ _ hq
  refine ⟨fun _ => (n * P.pow c n⁻¹)⁻¹, _, _, strict_ln_pow K L hp hl, by simp [hn, ht],
    hasDerivAt_const _ _, ?_, hF.mono fun v h => ⟨⟨h.1, rfl⟩, ⟨.inl hn, h.2⟩, ⟨⟨.inl hn, hq⟩, .inl ⟨hn, h1⟩⟩, rfl⟩⟩
  have h2 : I.exp (I.ln (c * P.pow t n) * n⁻¹) = P.pow c n⁻¹ * t := by
    rw [← ((hE _ h0.1.2).2 n⁻¹).2, hk, K.pow_int, K.pow_int, mul_zpow,
      ← (A.mul_int t n k h0.1.1).2, ← hk, mul_inv_cancel₀ hn, K.pow_one]
  rw [h2]
  generalize P.pow c n⁻¹ = r at h1 ⊢
  field_simp


theorem rule5_v2fractional_real : rule5.HoldsFX rule5.heads .real :=
  ⟨by simp [Supported, rule5.heads], fun E _ => rule5_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (LogCalc.realWith E) (hasExp_of_ln_real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule5_v2fractional_complex : rule5.HoldsFX rule5.heads .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule5.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule5_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E) (hasExp_of_ln_offLog E)

/-- RUBI 3.1.1 #6, where the logarithm is differentiable. -/
theorem rule6_holdsF (K : PowerCalc I P) (A : PowerAlg I P) (L : LogCalc I)
    (hE : ∀ u, I.lnDefined u → HasExp I P u) :
    AntiderivSubstHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals rule6.substs := by
  refine antiderivSubstHoldsF_at (by decide) fun env hcs t hF => ?_
  simp [rule6, CondF, DefinedF, evalF, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨hc, hn⟩ := hcs
  have hp := hF.mono fun v h => h.1.1
  have hl := hF.mono fun v h => h.1.2
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0.1.1
  have hX := fun v (h : I.lnDefined (c * P.pow v n)) => (hE _ h).2 n⁻¹
  refine ⟨_, _, _, strict_ln_pow K L hp hl, by simp [hn, ht],
    deriv_weight K A (w := 1) n (by simpa [ht] using hasDerivAt_id' t) (deriv_mul_pow K c h0.1.1)
      (hX t h0.1.2).1 (inv_mul_cancel₀ hn), ?_, hF.mono fun v h => ⟨⟨h.1, rfl⟩, ⟨.inl hn, h.2⟩,
        ⟨⟨h.1.1, .inl hn, (hX v h.1.2).1⟩, .inl ⟨hn, A.ne_zero _ _ (hX v h.1.2).1⟩⟩, rfl⟩⟩
  have h1 := A.ne_zero _ _ (hX t h0.1.2).1
  rw [← (hX t h0.1.2).2]
  generalize P.pow (c * P.pow t n) n⁻¹ = r at h1 ⊢
  field_simp


theorem rule6_v2fractional_real : rule6.HoldsFX rule6.heads .real :=
  ⟨by simp [Supported, rule6.heads], fun E _ => rule6_holdsF (PowerCalc.realWith E) (PowerAlg.realWith E)
    (LogCalc.realWith E) (hasExp_of_ln_real E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rule6_v2fractional_complex : rule6.HoldsFX rule6.heads .complex :=
  holdsFX_offCut_subst (by decide) (by simp [Supported, rule6.heads]) (fun _ _ => cutThin_of_moves (by decide))
    fun E _ => rule6_holdsF (Laws.offLog E).pow (Laws.offLog E).alg (LogCalc.offLog E) (hasExp_of_ln_offLog E)

end OSR.Rubi.S3_1_1
