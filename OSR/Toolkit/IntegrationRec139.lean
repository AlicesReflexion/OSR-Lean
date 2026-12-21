module

public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem integrationRec139_ti0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_ti1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_ti2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_ti3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_ti4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_tim1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_tim2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_tim3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)

theorem integrationRec139_tim4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)

end

end OSR.Toolkit
