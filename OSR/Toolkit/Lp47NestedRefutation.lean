module

public import OSR.Calculus
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp47NestedRefutation_sample (s : String) : K := if s="F" then 2 else if s="b" then 0 else 1

end

end OSR.Toolkit
