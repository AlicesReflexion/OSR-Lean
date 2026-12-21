module

public import OSR.Calculus
public import OSR.Expr
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_8.Proofs3
public import OSR.Rubi.C1.S1_1_2_8.Stated
public import OSR.Rubi.C1.S1_1_2_9.Proofs2
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Rubi.C1.S1_2_1_3.Proofs2
public import OSR.Rubi.C1.S1_2_1_3.Stated
public import OSR.Rubi.C1.S1_2_2_1.Proofs1
public import OSR.Rubi.C1.S1_2_2_1.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r1221c10_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_2_2_1.rule10.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_2_2_1.rule10,Interp.real,Defined,eval,im] at src
  grind

theorem r1221c11_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_2_2_1.rule11.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_2_2_1.rule11,Interp.real,Defined,eval,im] at src
  grind

theorem r1128c72_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_1_2_8.rule72.integrals[0].2) :
    env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_1_2_8.rule72,Interp.real,Defined,eval,im] at src
  grind

theorem r1128c52_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_1_2_8.rule52.integrals[0].2) :
    env "c"≠0 ∧ env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_1_2_8.rule52,Interp.real,Defined,eval,im] at src
  grind

theorem r1129c29_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_1_2_9.rule29.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_1_2_9.rule29,Interp.real,Defined,eval,im] at src
  grind

theorem r1213c35_necessary (env : String → ℝ)
    (src : Defined Interp.real env Rubi.S1_2_1_3.rule35.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by simp)
  project [Rubi.S1_2_1_3.rule35,Interp.real,Defined,eval,im] at src
  grind

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]
open Filter Topology

/-- Wildcards may vary with x. The guard and the source domain are checked
pointwise in the same environment. -/
def Varying (r : CRule) : Prop :=
  ∀ (ρ : ℝ → String → ℝ) (U : ℝ → ℝ) (t : ℝ),
    (∀ᶠ z in 𝓝 t, ∀ c ∈ r.conditions, c.Holds Interp.real (ρ z)) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.body) →
    (∀ᶠ z in 𝓝 t, Defined Interp.real (weightedEnv (ρ z) z (U z)) r.integrals[0]!.2) ∧
    ∀ Φ : ℝ → ℝ, HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.integrals[0]!.2) t →
      HasDerivAt Φ (eval Interp.real (weightedEnv (ρ t) t (U t)) r.body) t

theorem varying (r : CRule)
    (step : WeightedStep Interp.real r.conditions r.body r.integrals[0]!.2 (.int 1)) :
    Varying r := by
  intro ρ U t gs src
  have result := varying_recurrence step ρ U t 1 gs src (Eventually.of_forall (fun _ => by simp [eval]))
  simpa [Defined,eval] using result

theorem r1221c10Nondeg_varying : Varying Rubi.S1_2_2_1.rule10_nondegenerate := varying Rubi.S1_2_2_1.rule10_nondegenerate Rubi.S1_2_2_1.r1221c10Nondeg_weighted

theorem r1221c11Nondeg_varying : Varying Rubi.S1_2_2_1.rule11_nondegenerate := varying Rubi.S1_2_2_1.rule11_nondegenerate Rubi.S1_2_2_1.r1221c11Nondeg_weighted

theorem r1128c72Nondeg_varying : Varying Rubi.S1_1_2_8.rule72_nondegenerate := varying Rubi.S1_1_2_8.rule72_nondegenerate Rubi.S1_1_2_8.r1128c72Nondeg_weighted

theorem r1128c52Nondeg_varying : Varying Rubi.S1_1_2_8.rule52_nondegenerate := varying Rubi.S1_1_2_8.rule52_nondegenerate Rubi.S1_1_2_8.r1128c52Nondeg_weighted

theorem r1129c29Nondeg_varying : Varying Rubi.S1_1_2_9.rule29_nondegenerate := varying Rubi.S1_1_2_9.rule29_nondegenerate Rubi.S1_1_2_9.r1129c29Nondeg_weighted

theorem r1213c35Nondeg_varying : Varying Rubi.S1_2_1_3.rule35_nondegenerate := varying Rubi.S1_2_1_3.rule35_nondegenerate Rubi.S1_2_1_3.r1213c35Nondeg_weighted

end

end OSR.Toolkit
