module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section5_7StatedHalf

@[expose] public section

/-! # Records of `OSR.Rubi.Section5_7StatedHalf` -/

namespace OSR.Records.Section5_7StatedHalf

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section5_1_4.rubi514r43, ruleDecl := ``Rubi.Section5_1_4.rubi514r43,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi514r43_holdsF_real)] },
  { rule := Rubi.Section5_1_4.rubi514r44, ruleDecl := ``Rubi.Section5_1_4.rubi514r44,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi514r44_holdsF_real)] },
  { rule := Rubi.Section5_1_5.rubi515r25, ruleDecl := ``Rubi.Section5_1_5.rubi515r25,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi515r25_holdsF_real)] },
  { rule := Rubi.Section5_1_5.rubi515r26, ruleDecl := ``Rubi.Section5_1_5.rubi515r26,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi515r26_holdsF_real)] },
  { rule := Rubi.Section5_1_5.rubi515r17, ruleDecl := ``Rubi.Section5_1_5.rubi515r17,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi515r17_holdsF_real)] },
  { rule := Rubi.Section5_1_5.rubi515r18, ruleDecl := ``Rubi.Section5_1_5.rubi515r18,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi515r18_holdsF_real)] },
  { rule := Rubi.Section7_1_4.rubi714r22, ruleDecl := ``Rubi.Section7_1_4.rubi714r22,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi714r22_holdsF_real)] },
  { rule := Rubi.Section7_1_5.rubi715r13, ruleDecl := ``Rubi.Section7_1_5.rubi715r13,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi715r13_holdsF_real)] },
  { rule := Rubi.Section7_1_5.rubi715r9, ruleDecl := ``Rubi.Section7_1_5.rubi715r9,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi715r9_holdsF_real)] },
  { rule := Rubi.Section7_2_5.rubi725r11, ruleDecl := ``Rubi.Section7_2_5.rubi725r11,
    proofs := [(.real, ``Rubi.Section5_7StatedHalf.rubi725r11_holdsF_real)] }]

end OSR.Records.Section5_7StatedHalf
