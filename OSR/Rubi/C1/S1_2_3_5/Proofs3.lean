module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Registry
public import OSR.Rubi.C1.S1_2_3_5.Stated3
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_5

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule24_holdsF (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals rule24.substs := by
  refine antiderivSubstHoldsF_of_local fun env hcs t hF => ⟨(env "v1")⁻¹, env "v1", ?_⟩
  have h1 : env "v1" ≠ 0 := by
    simpa [CondF, DefinedF, evalF] using hcs (.ne (.var "v1") (.int 0)) (by simp [rule24])
  have h3 : env "n2" = 2 * env "n" := by
    simpa [CondF, DefinedF, evalF] using
      hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule24])
  have h2 : ∀ v, env "v1" * v * (env "v1")⁻¹ = v := fun v => by field_simp
  simp [rule24, DefinedF, DefinedArgsF, evalF, evalArgsF, substEnvF, substAtF, K.pow_neg_one, h1, h2, h3]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "v1") t, by tauto, ?_⟩
  field_simp

theorem rule24_v2fractional_real : CRule.HoldsFX rule24.heads rule24 .real :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ], fun E _ => rule24_holdsF (PowerCalc.realWith E)⟩

theorem rule24_v2fractional_complex : CRule.HoldsFX rule24.heads rule24 .complex :=
  ⟨by simp [Supported, rule24.heads, Heads.polyQ], fun E _ => rule24_holdsF (PowerCalc.complexWith E)⟩

end

end OSR.Rubi.S1_2_3_5
