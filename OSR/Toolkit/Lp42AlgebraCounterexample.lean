module

public import OSR.Calculus
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp42AlgebraCounterexample_env0 (s:String) : K := if s="b" then 0 else if s="m" then 3 else 1

end

end OSR.Toolkit
