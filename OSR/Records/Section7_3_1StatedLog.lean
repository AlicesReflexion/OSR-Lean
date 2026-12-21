module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_3_1StatedLog

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_3_1StatedLog` -/

namespace OSR.Records.Section7_3_1StatedLog

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_3_1.rubi731r3, ruleDecl := ``Rubi.Section7_3_1.rubi731r3,
    proofs := [(.real, ``Rubi.Section7_3_1StatedLog.rubi731r3_holdsF_real)] },
  { rule := Rubi.Section7_3_1.rubi731r4, ruleDecl := ``Rubi.Section7_3_1.rubi731r4,
    proofs := [(.real, ``Rubi.Section7_3_1StatedLog.rubi731r4_holdsF_real)] },
  { rule := Rubi.Section7_3_1List.rubi731r170, ruleDecl := ``Rubi.Section7_3_1List.rubi731r170,
    proofs := [(.real, ``Rubi.Section7_3_1StatedLog.rubi731r170_holdsF_real)] },
  { rule := Rubi.Section7_3_1List.rubi731r171, ruleDecl := ``Rubi.Section7_3_1List.rubi731r171,
    proofs := [(.real, ``Rubi.Section7_3_1StatedLog.rubi731r171_holdsF_real)] },
  { rule := Rubi.Section7_3_1List.rubi731r176, ruleDecl := ``Rubi.Section7_3_1List.rubi731r176,
    proofs := [(.real, ``Rubi.Section7_3_1StatedLog.rubi731r176_holdsF_real)] },
  { rule := Rubi.Section7_3_1List.rubi731r177, ruleDecl := ``Rubi.Section7_3_1List.rubi731r177,
    proofs := [(.real, ``Rubi.Section7_3_1StatedLog.rubi731r177_holdsF_real)] }]

end OSR.Records.Section7_3_1StatedLog
