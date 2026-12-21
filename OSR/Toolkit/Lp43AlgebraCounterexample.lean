module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined instance of the unmodified output must have a nonzero
determinant, including when a coefficient numerator also vanishes. -/
theorem lp43AlgebraCounterexample_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_5.rule2.result) :
    env "b"*env "c" - env "a"*env "d"≠0 := by
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simpa [Rubi.S1_1_2_5.rule2,Defined,eval,im,sub_eq_add_neg] using ok

def bad (s:String) : K := if s="b" ∨ s="d" ∨ s="f" then 0 else 1

end

end OSR.Toolkit
