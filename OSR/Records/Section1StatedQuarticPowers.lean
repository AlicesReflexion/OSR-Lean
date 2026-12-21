module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1StatedQuarticPowers

@[expose] public section

/-! # Records of `OSR.Rubi.Section1StatedQuarticPowers` -/

namespace OSR.Records.Section1StatedQuarticPowers

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_1_3_2.rubi1132r23, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r23,
    proofs := [(.real, ``Rubi.Section1StatedQuarticPowers.rubi1132r23_holdsF_real)] },
  { rule := Rubi.Section1_2_2_3.rubi1223r22, ruleDecl := ``Rubi.Section1_2_2_3.rubi1223r22,
    proofs := [(.real, ``Rubi.Section1StatedQuarticPowers.rubi1223r22_holdsF_real)] }]

end OSR.Records.Section1StatedQuarticPowers
