module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1_2_1_4StatedRecurrence

@[expose] public section

/-! # Records of `OSR.Rubi.Section1_2_1_4StatedRecurrence` -/

namespace OSR.Records.Section1_2_1_4StatedRecurrence

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_2_1_4List.rubi1214r51, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r51,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r51_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r52, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r52,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r52_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r84, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r84,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r84_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r85, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r85,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r85_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r76, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r76,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r76_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r92, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r92,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r92_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r93, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r93,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r93_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r86, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r86,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r86_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r87, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r87,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedRecurrence.rubi1214r87_holdsF_real)] }]

end OSR.Records.Section1_2_1_4StatedRecurrence
