module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_3StatedCounterexamples

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_3StatedCounterexamples` -/

namespace OSR.Records.Section7_3StatedCounterexamples

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_3_6.rubi733r13Expo, ruleDecl := ``Rubi.Section7_3_6.rubi733r13Expo,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r13Expo_counterexample_holdsF_real)] },
  { rule := Rubi.Section7_3_6.rubi733r14Expo, ruleDecl := ``Rubi.Section7_3_6.rubi733r14Expo,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r14Expo_counterexample_holdsF_real)] },
  { rule := Rubi.Section7_3_6.rubi733r15Expo, ruleDecl := ``Rubi.Section7_3_6.rubi733r15Expo,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r15Expo_counterexample_holdsF_real)] },
  { rule := Rubi.Section7_3_6.rubi733r22Expo, ruleDecl := ``Rubi.Section7_3_6.rubi733r22Expo,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r22Expo_counterexample_holdsF_real)] },
  { rule := Rubi.Section7_3_6.rubi733r23, ruleDecl := ``Rubi.Section7_3_6.rubi733r23,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r23_counterexample_holdsF_real)] },
  { rule := Rubi.Section7_3_6.rubi733r24, ruleDecl := ``Rubi.Section7_3_6.rubi733r24,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r24_counterexample_holdsF_real)] },
  { rule := Rubi.Section7_3_6.rubi733r25, ruleDecl := ``Rubi.Section7_3_6.rubi733r25,
    proofs := [],
    counterexamples := [(.real, ``Rubi.Section7_3StatedCounterexamples.rubi733r25_counterexample_holdsF_real)] }]

end OSR.Records.Section7_3StatedCounterexamples
