module

public import OSR.Calculus
public import OSR.Interp
public import OSR.Rule
public import OSR.Toolkit.Lp51Algebra
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem empty {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K)
    (env : String → K) (guards : ∀ c ∈ r1123c16.conditions, c.Holds I env) (z : K) :
    ¬ Defined I (Function.update env "x" z) r1123c16.body := by
  intro src
  have relation := guards r1123c16.conditions[1] (by exact List.getElem_mem ..)
  have two : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  simp [r1123c16,Cond.Holds,Defined,eval] at relation
  rcases hp : I.toInt? (env "p") with _|p
  · simp [r1123c16,Defined,eval,hp,two] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [r1123c16,Defined,eval,hp,hq,two] at src
  rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq] at relation
  have impossible : 2*(p+q+2)+1=0 := by
    apply (Int.cast_injective (α:=K))
    push_cast
    exact relation
  omega

end

end OSR.Toolkit
