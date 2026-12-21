module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section4_5_1_4StatedCotSec

@[expose] public section

/-! # Records of `OSR.Rubi.Section4_5_1_4StatedCotSec` -/

namespace OSR.Records.Section4_5_1_4StatedCotSec

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section4_5_1_4.rubi4514r18, ruleDecl := ``Rubi.Section4_5_1_4.rubi4514r18,
    proofs := [(.real, ``Rubi.Section4_5_1_4StatedCotSec.rubi4514r18_holdsF_real)] }]

end OSR.Records.Section4_5_1_4StatedCotSec
