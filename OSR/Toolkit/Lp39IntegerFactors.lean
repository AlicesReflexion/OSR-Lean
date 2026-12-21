module

public import Mathlib.Basic.Real.Sign
public import OSR.Calculus
public import OSR.Expr
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp39IntegerFactors_residual (I : Interp K) (cs : List Cond) (F H : Expr)
    (obl : ∀ env : String → K, (∀ g∈cs, g.Holds I env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) →
      (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
        eval I (Function.update env "x" t) F = eval I (Function.update env "x" t) H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  obtain ⟨defined,eq⟩ := obl env guards t source
  refine ⟨?_,?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact defined
  · intro Φ deriv
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [eq]
    simpa [eval,recEnv] using deriv ("I1",H) (by simp)

end

end OSR.Toolkit
