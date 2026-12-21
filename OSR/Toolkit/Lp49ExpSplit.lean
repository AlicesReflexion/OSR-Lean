module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Rubi.C2.S2_3.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp49ExpSplit

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

abbrev g1 := Cond.int Statements.e1

abbrev g2 := Cond.int Statements.e2

def lp49ExpSplit_repaired := {Rubi.S2_3.rule83 with id:=Rubi.S2_3.rule83.id++"_nondegenerate",conditions:=[g1,g2]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
variable {K : Type} [NontriviallyNormedField K]

theorem lp49ExpSplit_necessary (I : Interp K) (env : String → K) (t : K)
    (dom : Defined I (Function.update env "x" t) Statements.lp49ExpSplit_residual) :
    g1.Holds I env ∧ g2.Holds I env := by
  obtain ⟨⟨_,_,h1,n,hn,_⟩,_,h2,m,hm,_⟩ := dom
  exact ⟨by simpa [Cond.Holds,Defined,eval] using
           (show ∃ k, I.toInt? (env "a"*env "v")=some k from ⟨n,by simpa [eval] using hn⟩),
         ⟨by simpa [Defined,eval] using h2, ⟨m,by simpa [eval] using hm⟩⟩⟩

theorem lp49ExpSplit_native (f z a b v : ℂ) (hf : f≠0) (hz : z≠0) :
    f^(a*(v+b*Complex.log z))=f^(a*v)*z^(a*b*Complex.log f) := by
  simp only [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hz,← Complex.exp_add]
  congr 1
  ring

end

end OSR.Toolkit
