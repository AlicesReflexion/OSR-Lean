module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1StatedCounterexamplesI

@[expose] public section

/-! # Records of `OSR.Rubi.Section1StatedCounterexamplesI` -/

namespace OSR.Records.Section1StatedCounterexamplesI

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_1_3_2.rubi1132r27, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r27,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1StatedCounterexamplesI.rubi1132r27_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_1_3_2.rubi1132r36, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r36,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1StatedCounterexamplesI.rubi1132r36_counterexample_holdsF_real)] }]

end OSR.Records.Section1StatedCounterexamplesI
