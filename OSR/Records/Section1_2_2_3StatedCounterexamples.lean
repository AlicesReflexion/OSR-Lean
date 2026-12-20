module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1_2_2_3StatedCounterexamples

@[expose] public section

/-! # Records of `OSR.Rubi.Section1_2_2_3StatedCounterexamples` -/

namespace OSR.Records.Section1_2_2_3StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_2_2_3.rubi1223r62, ruleDecl := ``Rubi.Section1_2_2_3.rubi1223r62,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_2_2_3StatedCounterexamples.rubi1223r62_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_2_3.rubi1223r65, ruleDecl := ``Rubi.Section1_2_2_3.rubi1223r65,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_2_2_3StatedCounterexamples.rubi1223r65_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_2_3.rubi1223r95, ruleDecl := ``Rubi.Section1_2_2_3.rubi1223r95,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_2_2_3StatedCounterexamples.rubi1223r95_counterexample_holdsF_real)] },
  { rule := Rubi.Section1_2_2_3.r1223c69, ruleDecl := ``Rubi.Section1_2_2_3.r1223c69,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section1_2_2_3StatedCounterexamples.r1223c69_counterexample_holdsF_real)] }]

end OSR.Records.Section1_2_2_3StatedCounterexamples
