module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1StatedRewrites

@[expose] public section

/-! # Records of `OSR.Rubi.Section1StatedRewrites` -/

namespace OSR.Records.Section1StatedRewrites

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_1_2_9.rubi1129r105, ruleDecl := ``Rubi.Section1_1_2_9.rubi1129r105,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1129r105_holdsF_real)] },
  { rule := Rubi.Section1_1_2_9.rubi1129r176, ruleDecl := ``Rubi.Section1_1_2_9.rubi1129r176,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1129r176_holdsF_real)] },
  { rule := Rubi.Section1_1_1_4.r1114c41, ruleDecl := ``Rubi.Section1_1_1_4.r1114c41,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.r1114c41_holdsF_real)] },
  { rule := Rubi.Section1_2_1_1.r1211c4, ruleDecl := ``Rubi.Section1_2_1_1.r1211c4,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.r1211c4_holdsF_real)] },
  { rule := Rubi.Section1_1_3_1.r1131c35, ruleDecl := ``Rubi.Section1_1_3_1.r1131c35,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.r1131c35_holdsF_real)] },
  { rule := Rubi.Section1_1_3_3.rubi1133r2, ruleDecl := ``Rubi.Section1_1_3_3.rubi1133r2,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1133r2_holdsF_real)] },
  { rule := Rubi.Section1_1_3_4.rubi1134r10, ruleDecl := ``Rubi.Section1_1_3_4.rubi1134r10,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1134r10_holdsF_real)] },
  { rule := Rubi.Section1_1_3_3.rubi1133r56, ruleDecl := ``Rubi.Section1_1_3_3.rubi1133r56,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1133r56_holdsF_real)] },
  { rule := Rubi.Section1_1_3_4.rubi1134r69, ruleDecl := ``Rubi.Section1_1_3_4.rubi1134r69,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1134r69_holdsF_real)] },
  { rule := Rubi.Section1_1_1_3.rubi1113r1, ruleDecl := ``Rubi.Section1_1_1_3.rubi1113r1,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1113r1_holdsF_real)] },
  { rule := Rubi.Section1_1_1_3.rubi1113r60, ruleDecl := ``Rubi.Section1_1_1_3.rubi1113r60,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1113r60_holdsF_real)] },
  { rule := Rubi.Section1_2_1_2.r1212c76, ruleDecl := ``Rubi.Section1_2_1_2.r1212c76,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.r1212c76_holdsF_real)] },
  { rule := Rubi.Section1_2_1_2.rubi1212r87, ruleDecl := ``Rubi.Section1_2_1_2.rubi1212r87,
    proofs := [(.real, ``Rubi.Section1StatedRewrites.rubi1212r87_holdsF_real)] }]

end OSR.Records.Section1StatedRewrites
