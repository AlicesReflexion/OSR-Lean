module

public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Rubi.C5.S5_3_7.Stated

@[expose] public section
noncomputable section

/-! # Section 5.3.7: lemmas about its own rules

The subject: the corrected forms of rules 50 and 52.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus

def weightedCotTanhNondeg := lp41HyperRules_corrected Rubi.S5_3_7.rule50

def weightedCotCothNondeg := lp41HyperRules_corrected Rubi.S5_3_7.rule52

end

end OSR.Toolkit
