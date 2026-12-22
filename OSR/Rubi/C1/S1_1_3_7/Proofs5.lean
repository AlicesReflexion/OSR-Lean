module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_1_3_7.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_7

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule46_v2fractional_real : CRule.HoldsFX rule46.heads rule46 .real :=
  ⟨by simp [Supported, rule46.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule46_v2fractional_complex : CRule.HoldsFX rule46.heads rule46 .complex :=
  ⟨by simp [Supported, rule46.heads], fun _ _ => antiderivRecHoldsF_self (by decide)⟩

theorem rule47_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule47.conditions rule47.body rule47.result rule47.integrals rule47.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "v1") (.int 0)) (by simp [rule47])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rule47, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rule47_v2fractional_real : CRule.HoldsFX rule47.heads rule47 .real :=
  ⟨by simp [Supported, rule47.heads, Heads.polyQ], fun E _ => rule47_holdsF (PowerCalc.realWith E)⟩

theorem rule47_v2fractional_complex : CRule.HoldsFX rule47.heads rule47 .complex :=
  ⟨by simp [Supported, rule47.heads, Heads.polyQ], fun E _ => rule47_holdsF (PowerCalc.complexWith E)⟩

end

end OSR.Rubi.S1_1_3_7
