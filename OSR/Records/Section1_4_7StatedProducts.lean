module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section1_4_7StatedProducts

@[expose] public section

/-! # Records of `OSR.Rubi.Section1_4_7StatedProducts` -/

namespace OSR.Records.Section1_4_7StatedProducts

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_3_7.rubi734r8, ruleDecl := ``Rubi.Section7_3_7.rubi734r8,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi734r8_holdsF_real)] },
  { rule := Rubi.Section7_3_7.rubi734r10, ruleDecl := ``Rubi.Section7_3_7.rubi734r10,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi734r10_holdsF_real)] },
  { rule := Rubi.Section4_7_6.rubi476r14, ruleDecl := ``Rubi.Section4_7_6.rubi476r14,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi476r14_holdsF_real)] },
  { rule := Rubi.Section4_7_4.rubi474r10, ruleDecl := ``Rubi.Section4_7_4.rubi474r10,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi474r10_holdsF_real)] },
  { rule := Rubi.Section4_7_4.rubi474r11, ruleDecl := ``Rubi.Section4_7_4.rubi474r11,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi474r11_holdsF_real)] },
  { rule := Rubi.Section1_1_3_2.rubi1132r96, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r96,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi1132r96_holdsF_real)] },
  { rule := Rubi.Section1_1_3_2.rubi1132r97, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r97,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi1132r97_holdsF_real)] },
  { rule := Rubi.Section1_1_3_2.rubi1132r98, ruleDecl := ``Rubi.Section1_1_3_2.rubi1132r98,
    proofs := [(.real, ``Rubi.Section1_4_7StatedProducts.rubi1132r98_holdsF_real)] }]

end OSR.Records.Section1_4_7StatedProducts
