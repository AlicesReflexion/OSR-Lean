module

public import OSR.Rubi.C2.S2_3.Proofs5

meta import OSR.Rubi.C2.S2_3.Proofs5

@[expose] public section

open OSR OSR.Calculus

-- The migration retains the original FreeQ parameters and adds no condition.
#guard OSR.Rubi.S2_3.listRule1.conditions.isEmpty
#guard OSR.Rubi.S2_3.listRule1.independent == ["F", "a", "b", "c", "n"]
#guard OSR.Rubi.S2_3.listRule1.wellFormed
#guard OSR.Rubi.S2_3.listRule1.shape == .antideriv

-- The counterexample is a kernel-checked negation of the original real rule.
example : ¬ OSR.Rubi.S2_3.listRule1.Holds .real := OSR.Rubi.S2_3.listRule1_counterexample_real
