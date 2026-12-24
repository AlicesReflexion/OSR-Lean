module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C3.S3_1_5.Stated4
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule
public import OSR.Toolkit.AffineSubstitution
public import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S3_1_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule52_v2fractional_real : CRule.HoldsFX rule52.heads rule52 .real :=
  ⟨by simp [Supported, rule52.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule52_v2fractional_complex : CRule.HoldsFX rule52.heads rule52 .complex :=
  ⟨by simp [Supported, rule52.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule36_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule36.conditions rule36.body rule36.result rule36.integrals rule36.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "v1") (.int 0)) (by simp [rule36])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rule36, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rule36_v2fractional_real : CRule.HoldsFX rule36.heads rule36 .real :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_holdsF (PowerCalc.realWith E)⟩

theorem rule36_v2fractional_complex : CRule.HoldsFX rule36.heads rule36 .complex :=
  ⟨by simp [Supported, rule36.heads], fun E _ => rule36_holdsF (PowerCalc.complexWith E)⟩

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule41_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule41.x rule41.conditions rule41.body rule41.result
      rule41.integrals rule41.substs :=
  antiderivSubstHoldsF_affine K "v0" "v1" (fun _ hc => ne_zero_of_ne (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_div K hb (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    (by
        have := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        simp only [evalF, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at this
        first | ring1 | linear_combination this | linear_combination -this)
    rfl hb) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    .linear_self))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    .linear_self))) (.var rfl) (by decide))

theorem rule41_v2fractional_real : CRule.HoldsFX rule41.heads rule41 .real :=
  ⟨by simp [Supported, rule41.heads], fun E _ =>
    rule41_substF (PowerCalc.realWith E) (Toolkit.PowerAlg.realWith E)⟩

theorem rule41_v2fractional_complex : CRule.HoldsFX rule41.heads rule41 .complex :=
  ⟨by simp [Supported, rule41.heads], fun E _ =>
    rule41_substF (PowerCalc.complexWith E) (Toolkit.PowerAlg.complexWith E)⟩

end

end OSR.Rubi.S3_1_5
