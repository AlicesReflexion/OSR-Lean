module

public import OSR.HeadSemantics
public import OSR.Heads.Erf
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 2.3: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S2_3
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #10, for every value of -b ln(F) with a square root. -/
def rule11_complexCoefficients : CRule where
  id := "integration.rubi_2_3_r10_complex_coefficients"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "F") (.var "a")) (.app2 .root (.const .pi) (.int 2))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.int 0)]
  priority := 203321
  description := "RUBI 2.3 #10"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:10" "2 Exponentials/2.3 Miscellaneous exponentials.m#10"

/-- The heads `rule11_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule11_complexCoefficients.heads : List OSR.HeadSem := [OSR.Heads.erf]

/-- RUBI 2.3 #66, for all values of -a ln(F) and -b ln(F) with a square root. -/
def rule81_complexCoefficients : CRule where
  id := "integration.rubi_2_3_r66_complex_coefficients"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4)))) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.app1 .exp (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.var "x") (.int (-1))))]))) (.pow (.app2 .mul (.int 4) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2))) (.int (-1)))))
  independent := ["F", "a", "b"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .ln (.var "F"))) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .ln (.var "F"))) (.int 2)) (.int 0)]
  priority := 203389
  description := "RUBI 2.3 #66"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:66" "2 Exponentials/2.3 Miscellaneous exponentials.m#66"

/-- The heads `rule81_complexCoefficients` uses, with their registered meanings. -/
noncomputable def rule81_complexCoefficients.heads : List OSR.HeadSem := [OSR.Heads.erf]

end OSR.Rubi.S2_3
