module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp48LogProportional

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined residual forces the disjunction in the repair. -/
theorem lp48LogBoundary_necessary (I : Interp K) (env : String → K) (z : K)
    (out : Defined I (Function.update env "x" z) (Statements.wrapped Statements.outputBase)) :
    env "d"≠0 ∨ env "p"=0 := by
  by_cases d : env "d"=0
  · right
    have inv := out.2.1.1.2.1.1.2
    have minus : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
    rcases hp : I.toInt? (env "p") with _|p
    · simp [Defined,eval,hp,d,minus] at inv
    have pe := (I.toInt?_eq _ _).1 hp
    by_cases zero : p=0
    · simp [pe,zero]
    · simp [Defined,eval,d,hp,minus,zero_zpow p zero] at inv
  · exact Or.inl d

def lp48LogBoundary_sample (p : K) (k : String) : K :=
  if k="b" ∨ k="d" ∨ k="s" then 0 else if k="p" then p else 1

end

end OSR.Toolkit
