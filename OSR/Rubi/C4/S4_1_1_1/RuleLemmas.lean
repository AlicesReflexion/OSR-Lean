module

public import OSR.Toolkit.Sine
public import OSR.Rubi.C4.S4_1_1_1.Stated

@[expose] public section
noncomputable section

/-! # Section 4.1.1.1: lemmas about its own rules

The subject: where rule 5 is defined.
Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem lp43PhaseShift_necessary (I : Interp K) (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.S4_1_1_1.rule5.result ↔ env "d" ≠ 0 := by
  simp [Rubi.S4_1_1_1.rule5,Defined,eval,toInt_neg_one]

theorem source_domain (I : Interp K) [CharZero K] (env : String → K) (t : K) :
    Defined I (Function.update env "x" t) Rubi.S4_1_1_1.rule5.body := by
  simp [Rubi.S4_1_1_1.rule5, Defined, eval, toInt_neg_one]

end

end OSR.Toolkit
