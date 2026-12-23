module

public import OSR.Toolkit.TrinomialProducts
public import OSR.Rubi.C1.S1_2_1_2.Stated

@[expose] public section
noncomputable section

/-! # Section 1.2.1.2: lemmas about its own rules

The subject: a quadratic that the conditions of rule 1 make constant.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem constantQuadratic (env : String → 𝕜)
    (hc : ∀ c ∈ Rubi.S1_2_1_2.rule1_constant.conditions, c.Holds I env) (t : 𝕜) :
    (Defined I (Function.update env "x" t) Statements.quadratic → Defined I env Statements.constantFactor_scalar) ∧
    eval I (Function.update env "x" t) Statements.quadratic = eval I env Statements.constantFactor_scalar := by
  have h := hc Rubi.S1_2_1_2.rule1_constant.conditions[0]! (by simp [Rubi.S1_2_1_2.rule1_constant])
  have hz := hc (.eq (.var "c") (.int 0)) (by simp [Rubi.S1_2_1_2.rule1_constant])
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [Cond.Holds, Defined, eval] at hz
  norm_num [Rubi.S1_2_1_2.rule1_constant, Cond.Holds, Defined, eval, two, hz] at h
  norm_num [Statements.quadratic, Statements.constantFactor_scalar, Statements.linearParts_affine, Defined, eval, two, hz, h]

end

end OSR.Toolkit
