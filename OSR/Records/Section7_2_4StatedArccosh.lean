module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section7_2_4StatedArccosh

@[expose] public section

/-! # Records of `OSR.Rubi.Section7_2_4StatedArccosh` -/

namespace OSR.Records.Section7_2_4StatedArccosh

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := Rubi.Section7_2_4.rubi724r14, ruleDecl := ``Rubi.Section7_2_4.rubi724r14,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r14_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r15, ruleDecl := ``Rubi.Section7_2_4.rubi724r15,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r15_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r30, ruleDecl := ``Rubi.Section7_2_4.rubi724r30,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r30_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r31, ruleDecl := ``Rubi.Section7_2_4.rubi724r31,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r31_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r20, ruleDecl := ``Rubi.Section7_2_4.rubi724r20,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r20_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r21, ruleDecl := ``Rubi.Section7_2_4.rubi724r21,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r21_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r11, ruleDecl := ``Rubi.Section7_2_4.rubi724r11,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r11_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r23, ruleDecl := ``Rubi.Section7_2_4.rubi724r23,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r23_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r7, ruleDecl := ``Rubi.Section7_2_4.rubi724r7,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r7_holdsF_real)] },
  { rule := Rubi.Section7_2_4.rubi724r9, ruleDecl := ``Rubi.Section7_2_4.rubi724r9,
    proofs := [(.real, ``Rubi.Section7_2_4StatedArccosh.rubi724r9_holdsF_real)] }]

end OSR.Records.Section7_2_4StatedArccosh
