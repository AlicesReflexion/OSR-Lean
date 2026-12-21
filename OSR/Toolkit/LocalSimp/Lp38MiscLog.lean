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
open OSR OSR.Calculus Filter Topology
open OSR.IntegrationNum1
open IntegrationNum1

theorem lp38MiscLog_readCast (k : ℤ) : intValue? (k:ℂ)=some k := (intValue?_eq _ _).2 rfl

theorem lp38MiscLog_readNegOne : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem lp38MiscLog_readZero : intValue? (0:ℂ) = some 0 := (intValue?_eq _ _).2 (by norm_num)

theorem readCastNext (k : ℤ) : intValue? ((k:ℂ)+1) = some (k+1) :=
  (intValue?_eq _ _).2 (by push_cast; ring)

end

end OSR.Toolkit
