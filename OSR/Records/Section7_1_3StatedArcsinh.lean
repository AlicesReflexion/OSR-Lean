module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_1_3StatedArcsinh

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_1_3StatedArcsinh` -/

namespace OSR.Records.Section7_1_3StatedArcsinh

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_1_3.rubi713r5, ruleDecl := ``Rubi.Section7_1_3.rubi713r5,
    proofs := [(.real, ``Rubi.Section7_1_3StatedArcsinh.rubi713r5_holdsF_real)] }]

end OSR.Records.Section7_1_3StatedArcsinh
