module

public import OSR.Calculus
public import OSR.Handoff.Lp37LogBoundary
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
open OSR.Lp37LogBoundary

theorem lp37LogSetB_readM2 : intValue? (-2:ℂ)=some (-2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37LogSetB_readM1 : intValue? (-1:ℂ)=some (-1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37LogSetB_readP0 : intValue? (0:ℂ)=some (0:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37LogSetB_readP1 : intValue? (1:ℂ)=some (1:ℤ) := (intValue?_eq _ _).2 (by norm_num)

theorem lp37LogSetB_readP2 : intValue? (2:ℂ)=some (2:ℤ) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
