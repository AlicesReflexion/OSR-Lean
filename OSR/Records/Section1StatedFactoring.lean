module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1StatedFactoring

@[expose] public section

/-! # Records of `OSR.Rubi.Section1StatedFactoring` -/

namespace OSR.Records.Section1StatedFactoring

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section1_2_2_2.rubi1222r25, ruleDecl := ``Rubi.Section1_2_2_2.rubi1222r25,
    proofs := [(.real, ``Rubi.Section1StatedFactoring.rubi1222r25_holdsF_real)] },
  { rule := Rubi.Section1_2_2_2.r1222c31, ruleDecl := ``Rubi.Section1_2_2_2.r1222c31,
    proofs := [(.real, ``Rubi.Section1StatedFactoring.r1222c31_holdsF_real)] },
  { rule := Rubi.Section1_2_2_2.rubi1222r24, ruleDecl := ``Rubi.Section1_2_2_2.rubi1222r24,
    proofs := [(.real, ``Rubi.Section1StatedFactoring.rubi1222r24_holdsF_real)] },
  { rule := Rubi.Section1_2_2_2.r1222c30, ruleDecl := ``Rubi.Section1_2_2_2.r1222c30,
    proofs := [(.real, ``Rubi.Section1StatedFactoring.r1222c30_holdsF_real)] },
  { rule := Rubi.Section1_2_2_2.r1222c1, ruleDecl := ``Rubi.Section1_2_2_2.r1222c1,
    proofs := [(.real, ``Rubi.Section1StatedFactoring.r1222c1_holdsF_real)] },
  { rule := Rubi.Section1_1_3_2.rubi1132r5, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r5,
    proofs := [(.real, ``Rubi.Section1StatedFactoring.rubi1132r5_holdsF_real)] }]

end OSR.Records.Section1StatedFactoring
