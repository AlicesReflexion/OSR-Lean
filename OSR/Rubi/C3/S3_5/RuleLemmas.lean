module

public import OSR.Toolkit.LogarithmProducts
public import OSR.Rubi.C3.S3_5.Stated

@[expose] public section
noncomputable section

/-! # Section 3.5: lemmas about its own rules

The subject: the corrected form of rule 41.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology

def lp49LogSwap_repaired := {Rubi.S3_5.rule41 with id:=Rubi.S3_5.rule41.id++"_nondegenerate",conditions:=[.int (Statements.expo "f")]}

end

end OSR.Toolkit
