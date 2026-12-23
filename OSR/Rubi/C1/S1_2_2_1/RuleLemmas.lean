module

public import OSR.Toolkit.TrinomialProducts
public import OSR.Rubi.C1.S1_2_2_1.Stated

@[expose] public section
noncomputable section

/-! # Section 1.2.2.1: lemmas about its own rules

The subject: where rule 24 is defined.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology

theorem source (env : String → ℝ) (x : ℝ) :
    Defined Interp.real (Function.update env "x" x) Rubi.S1_2_2_1.rule24.body ↔ 0<P (env "b") (env "c") x := by
  simp [Rubi.S1_2_2_1.rule24,Defined,eval,Interp.real,intValue_real_two,intValue_real_four,intValue_real_neg_one,P,Real.sqrt_eq_zero']
  exact le_of_lt

end

end OSR.Toolkit
