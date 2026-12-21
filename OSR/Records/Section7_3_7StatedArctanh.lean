module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_3_7StatedArctanh

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_3_7StatedArctanh` -/

namespace OSR.Records.Section7_3_7StatedArctanh

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_3_7.rubi734r30, ruleDecl := ``Rubi.Section7_3_7.rubi734r30,
    proofs := [(.real, ``Rubi.Section7_3_7StatedArctanh.rubi734r30_holdsF_real)] }]

end OSR.Records.Section7_3_7StatedArctanh
