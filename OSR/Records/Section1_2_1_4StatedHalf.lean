module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1_2_1_4StatedHalf

@[expose] public section

/-! # Records of `OSR.Rubi.Section1_2_1_4StatedHalf` -/

namespace OSR.Records.Section1_2_1_4StatedHalf

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_2_1_4List.rubi1214r102,
    ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r102,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedHalf.rubi1214r102_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r103,
    ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r103,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedHalf.rubi1214r103_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r61, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r61,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedHalf.rubi1214r61_holdsF_real)] },
  { rule := Rubi.Section1_2_1_4List.rubi1214r62, ruleDecl := ``Rubi.Section1_2_1_4List.rubi1214r62,
    proofs := [(.real, ``Rubi.Section1_2_1_4StatedHalf.rubi1214r62_holdsF_real)] }]

end OSR.Records.Section1_2_1_4StatedHalf
