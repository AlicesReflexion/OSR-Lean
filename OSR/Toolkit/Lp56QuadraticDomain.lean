module

public import OSR.Calculus
public import OSR.Toolkit.LocalSimp.Lp56QuadraticDomain
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.lp56QuadraticDomain_two _root_.OSR.Toolkit.lp56QuadraticDomain_one _root_.OSR.Toolkit.lp56QuadraticDomain_mone
open OSR OSR.Calculus Filter Topology

def lp56QuadraticDomain_sample (n : ℝ) (s : String) : ℝ :=
  if s="n" then n else if s="c" ∨ s="p" ∨ s="u" then 1 else 0

end

end OSR.Toolkit
