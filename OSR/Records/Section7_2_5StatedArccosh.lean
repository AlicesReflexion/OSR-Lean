module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_2_5StatedArccosh

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_2_5StatedArccosh` -/

namespace OSR.Records.Section7_2_5StatedArccosh

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_2_5.rubi725r4, ruleDecl := ``Rubi.Section7_2_5.rubi725r4,
    proofs := [(.real, ``Rubi.Section7_2_5StatedArccosh.rubi725r4_holdsF_real)] }]

end OSR.Records.Section7_2_5StatedArccosh
