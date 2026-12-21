module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section5_1_4StatedArcsin

@[expose] public section

/-! # Records of `OSR.Rubi.Section5_1_4StatedArcsin` -/

namespace OSR.Records.Section5_1_4StatedArcsin

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section5_1_4.rubi514r11, ruleDecl := ``Rubi.Section5_1_4.rubi514r11,
    proofs := [(.real, ``Rubi.Section5_1_4StatedArcsin.rubi514r11_holdsF_real)] },
  { rule := Rubi.Section5_1_4.rubi514r12, ruleDecl := ``Rubi.Section5_1_4.rubi514r12,
    proofs := [(.real, ``Rubi.Section5_1_4StatedArcsin.rubi514r12_holdsF_real)] },
  { rule := Rubi.Section5_1_4.rubi514r17, ruleDecl := ``Rubi.Section5_1_4.rubi514r17,
    proofs := [(.real, ``Rubi.Section5_1_4StatedArcsin.rubi514r17_holdsF_real)] },
  { rule := Rubi.Section5_1_4.rubi514r18, ruleDecl := ``Rubi.Section5_1_4.rubi514r18,
    proofs := [(.real, ``Rubi.Section5_1_4StatedArcsin.rubi514r18_holdsF_real)] }]

end OSR.Records.Section5_1_4StatedArcsin
