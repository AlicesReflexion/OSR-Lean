module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_6.Proofs
public import OSR.Rubi.C1.S1_1_2_6.Stated
public import OSR.Rule
public import OSR.Toolkit.LocalSimp.Lp45RepeatedQuadraticCases
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.readN2 _root_.OSR.Toolkit.readN1 _root_.OSR.Toolkit.read2 _root_.OSR.Toolkit.lp45RepeatedQuadraticCases_read1 _root_.OSR.Toolkit.lp45RepeatedQuadraticCases_read0
open OSR OSR.Calculus Filter Topology

theorem applies : ∃ (env : String → ℝ) (t : ℝ),
    (∀ c ∈ Rubi.S1_1_2_6.rule7_nondegenerate.conditions, c.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) Rubi.S1_1_2_6.rule7_nondegenerate.body) ∧
    eval .real (Function.update env "x" t) Rubi.S1_1_2_6.rule7_nondegenerate.body ≠ 0 := by
  refine ⟨Rubi.S1_1_2_6.sample 1 2 1,1,?_,(Rubi.S1_1_2_6.active 1 2 1 (by norm_num)).2⟩
  norm_num [Rubi.S1_1_2_6.rule7_nondegenerate,Rubi.S1_1_2_6.rule7,Rubi.S1_1_2_6.sample,Cond.Holds,Defined,eval,Interp.real]

end

end OSR.Toolkit
