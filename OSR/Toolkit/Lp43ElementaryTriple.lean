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
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

abbrev lp43ElementaryTriple_holes := ["I1","I2","I3"]

abbrev minusTerm (k : Expr) (h : String) := Expr.app2 .mul (.int (-1)) (.app2 .mul k (.var h))

abbrev sum3 (A B C : Expr) :=
  Expr.app2 .add (.app2 .add (.app2 .mul A (.var "I1")) (minusTerm B "I2")) (minusTerm C "I3")

theorem result3_defined (F G X Y Z : Expr) (cs : List Cond)
    (h : AntiderivRecHolds Interp.real "x" cs F G [("I1",X),("I2",Y),("I3",Z)])
    (env : String → ℝ) (gs : ∀ g ∈ cs, g.Holds .real env) (t : ℝ)
    (source : ∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) F) :
    ∃ Φ, Defined .real (recEnv env lp43ElementaryTriple_holes Φ "x" t) G := by
  let Φ : String → ℝ → ℝ := fun k x => eval .real (Function.update env "x" t)
    (if k="I1" then X else if k="I2" then Y else Z) * x
  refine ⟨Φ,((h env gs t source).2 Φ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl <;> simpa [Φ] using (hasDerivAt_id' t).const_mul _

end

end OSR.Toolkit
