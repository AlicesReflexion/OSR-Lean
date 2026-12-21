module

public import OSR.Calculus
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem lp37LogConstant_readCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl

theorem lp37LogConstant_readNext (k : ℤ) : intValue? ((k:ℂ)+1)=some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

theorem lp37LogConstant_readZero : intValue? (0:ℂ)=some 0 := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
