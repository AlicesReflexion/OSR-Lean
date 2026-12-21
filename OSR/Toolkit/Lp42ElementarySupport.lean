module

public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.Interp
public import OSR.RecLin
public import OSR.Rule
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def lp42ElementarySupport_leftFactor : Expr → Expr
  | .app2 .mul a _ => a
  | _ => .int 0

theorem result_defined (I : Interp ℝ) (F G H1 H2 : Expr) (cs : List Cond)
    (h : AntiderivRecHolds I "x" cs F G [("I1",H1),("I2",H2)])
    (env : String → ℝ) (guards : ∀ g ∈ cs, g.Holds I env) (t : ℝ)
    (source : ∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) :
    ∃ Φ, Defined I (recEnv env ["I1","I2"] Φ "x" t) G := by
  let Φ : String → ℝ → ℝ := fun k x => (if k="I1" then eval I (Function.update env "x" t) H1
    else eval I (Function.update env "x" t) H2) * x
  refine ⟨Φ,((h env guards t source).2 Φ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> simpa [Φ] using (hasDerivAt_id' t).const_mul _

end

end OSR.Toolkit
