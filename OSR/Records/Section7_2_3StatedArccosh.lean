module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_2_3StatedArccosh

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_2_3StatedArccosh` -/

namespace OSR.Records.Section7_2_3StatedArccosh

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_2_3.rubi723r6, ruleDecl := ``Rubi.Section7_2_3.rubi723r6,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r6_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r7, ruleDecl := ``Rubi.Section7_2_3.rubi723r7,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r7_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r8, ruleDecl := ``Rubi.Section7_2_3.rubi723r8,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r8_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r9, ruleDecl := ``Rubi.Section7_2_3.rubi723r9,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r9_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r12, ruleDecl := ``Rubi.Section7_2_3.rubi723r12,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r12_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r13, ruleDecl := ``Rubi.Section7_2_3.rubi723r13,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r13_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r10, ruleDecl := ``Rubi.Section7_2_3.rubi723r10,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r10_holdsF_real)] },
  { rule := Rubi.Section7_2_3.rubi723r11, ruleDecl := ``Rubi.Section7_2_3.rubi723r11,
    proofs := [(.real, ``Rubi.Section7_2_3StatedArccosh.rubi723r11_holdsF_real)] }]

end OSR.Records.Section7_2_3StatedArccosh
