module

public import OSR.Toolkit.Exponential
public import OSR.Rubi.C2.S2_3.Stated

@[expose] public section
noncomputable section

/-! # Section 2.3: lemmas about its own rules

The subject: the corrected form of rule 83.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted

def lp49ExpSplit_repaired := {Rubi.S2_3.rule83 with id:=Rubi.S2_3.rule83.id++"_nondegenerate",conditions:=[g1,g2]}

end

end OSR.Toolkit
