module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section4StatedTrigRewrites

@[expose] public section

/-! # Records of `OSR.Rubi.Section4StatedTrigRewrites` -/

namespace OSR.Records.Section4StatedTrigRewrites

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section4_1_7.rubi417r24, ruleDecl := ``Rubi.Section4_1_7.rubi417r24,
    proofs := [(.real, ``Rubi.Section4StatedTrigRewrites.rubi417r24_holdsF_real)] },
  { rule := Rubi.Section4_5_1_4.rubi4514r17, ruleDecl := ``Rubi.Section4_5_1_4.rubi4514r17,
    proofs := [(.real, ``Rubi.Section4StatedTrigRewrites.rubi4514r17_holdsF_real)] },
  { rule := Rubi.Section4_1_1_3.rubi4113r26, ruleDecl := ``Rubi.Section4_1_1_3.rubi4113r26,
    proofs := [(.real, ``Rubi.Section4StatedTrigRewrites.rubi4113r26_holdsF_real)] },
  { rule := Rubi.Section4_1_0_2.rubi4102r10, ruleDecl := ``Rubi.Section4_1_0_2.rubi4102r10,
    proofs := [(.real, ``Rubi.Section4StatedTrigRewrites.rubi4102r10_holdsF_real)] }]

end OSR.Records.Section4StatedTrigRewrites
