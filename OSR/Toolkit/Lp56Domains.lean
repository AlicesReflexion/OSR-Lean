module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C7.S7_3_6.Proofs2
public import OSR.Rule
public import OSR.Toolkit.Lp56Rules
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem atanh_active (r : CRule) (hr : r=Rubi.S7_3_6.rule41_nondegenerate ∨ r=Rubi.S7_3_6.rule43_nondegenerate) :
    ∃ env : String → ℝ, (∀ g ∈ r.conditions, g.Holds .real env) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env r.x x) r.body) ∧
      eval .real (Function.update env r.x 0) r.body ≠ 0 := by
  refine ⟨Rubi.S7_3_6.exampleEnv 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    rcases hr with h|h <;> subst r <;>
    norm_num [Rubi.S7_3_6.rule41_nondegenerate,Rubi.S7_3_6.rule43_nondegenerate,atanhExp,weightedAtanhExp,
      Cond.Holds,Defined,eval,Interp.real,Rubi.S7_3_6.exampleEnv,Rubi.S7_3_6.oneInt,Rubi.S7_3_6.negInt]

end

end OSR.Toolkit
