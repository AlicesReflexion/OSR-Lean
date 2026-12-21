module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import OSR.Calculus
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Interp
public import OSR.Rubi.C3.S3_5.Stated
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements.Lp49LogSwap

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

def lp49LogSwap_repaired := {Rubi.S3_5.rule41 with id:=Rubi.S3_5.rule41.id++"_nondegenerate",conditions:=[.int (Statements.expo "f")]}

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined residual requires exactly the appended integer-exponent condition. -/
theorem lp49LogSwap_necessary (I : Interp K) (env : String → K) (x : K)
    (dom : Defined I (Function.update env "x" x) (Statements.power "u" "f")) :
    (Cond.int (Statements.expo "f")).Holds I env := by
  obtain ⟨_,h,n,hn,_⟩ := dom
  exact ⟨by simpa [Defined,eval] using h, ⟨n,by simpa [eval] using hn⟩⟩

/-- Both principal powers use precisely the same product inside exp. -/
theorem lp49LogSwap_native (f u a : ℂ) (hf : f≠0) (hu : u≠0) :
    f^(a*Complex.log u)=u^(a*Complex.log f) := by
  rw [Complex.cpow_def_of_ne_zero hf,Complex.cpow_def_of_ne_zero hu]
  congr 1
  ring

end

end OSR.Toolkit
