module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_1_4StatedArcsinh

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_1_4StatedArcsinh` -/

namespace OSR.Records.Section7_1_4StatedArcsinh

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_1_4.rubi714r6, ruleDecl := ``Rubi.Section7_1_4.rubi714r6,
    proofs := [(.real, ``Rubi.Section7_1_4StatedArcsinh.rubi714r6_holdsF_real)] },
  { rule := Rubi.Section7_1_4.rubi714r9, ruleDecl := ``Rubi.Section7_1_4.rubi714r9,
    proofs := [(.real, ``Rubi.Section7_1_4StatedArcsinh.rubi714r9_holdsF_real)] }]

end OSR.Records.Section7_1_4StatedArcsinh
