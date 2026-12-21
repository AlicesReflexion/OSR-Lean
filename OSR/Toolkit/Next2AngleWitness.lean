module

public import OSR.Calculus
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Rubi.C5.S5_3_7.Proofs2
public import OSR.Rubi.C5.S5_3_7.Proofs3
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

def Attained (r : CRule) : Prop :=
  let ρ : String → ℝ := fun _ => 1
  (∀ g ∈ r.conditions, g.Holds Interp.real ρ) ∧
  (∀ᶠ t in 𝓝 (0 : ℝ), Defined Interp.real (Function.update ρ "x" t) r.body) ∧
  eval Interp.real (Function.update ρ "x" 0) r.body ≠ 0

theorem next2AngleWitness_i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)

theorem rubi537r47Nondeg_admissible : Attained Rubi.S5_3_7.rule49_nondegenerate := by
  norm_num [Attained, Rubi.S5_3_7.rule49_nondegenerate, Cond.Holds, Defined, eval, Interp.real, next2AngleWitness_i1, Real.tanh_eq_sinh_div_cosh]
  exact (Real.cosh_pos 1).ne'

theorem rubi537r49Nondeg_admissible : Attained Rubi.S5_3_7.rule51_nondegenerate := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), 1+t ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
  norm_num [Attained, Rubi.S5_3_7.rule51_nondegenerate, Cond.Holds, Defined, eval, Interp.real, Fn.coth, next2AngleWitness_i1, Real.tanh_eq_sinh_div_cosh]
  exact ⟨hn, (Real.cosh_pos 1).ne'⟩

end

end OSR.Toolkit
