module

public import OSR.FractionalPower.Entry
public import OSR.Rubi.Section2_1

@[expose] public section

/-! # Records of RUBI 2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p -/

namespace OSR.Records.Section2_1

open OSR OSR.Calculus OSR.FractionalPower

/-- The records of this section under `fractional_powers/1`. -/
def fractionalRecords : List Entry := [
  { rule := IntegrationNum1.rubi21r9Nondeg, ruleDecl := ``IntegrationNum1.rubi21r9Nondeg,
    proofs := [(.real, ``Rubi.Section2_1.rubi21r9Nondeg_holdsF_real),
      (.complex, ``Rubi.Section2_1.rubi21r9Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi21r10Nondeg, ruleDecl := ``IntegrationNum1.rubi21r10Nondeg,
    proofs := [(.real, ``Rubi.Section2_1.rubi21r10Nondeg_holdsF_real),
      (.complex, ``Rubi.Section2_1.rubi21r10Nondeg_holdsF_complex)] },
  { rule := Rubi.Section2_1.r21c14, ruleDecl := ``Rubi.Section2_1.r21c14,
    proofs := [(.real, ``Rubi.Section2_1.r21c14_holdsF_real),
      (.complex, ``Rubi.Section2_1.r21c14_holdsF_complex)] }]

end OSR.Records.Section2_1
