module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 9.3: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S9_3
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 9.3 #18, for every -a/b with a square root other than 0. -/
def rule59_complexCoefficients : CRule where
  id := "integration.rubi_9_4_r18_complex_coefficients"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "v") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "v")) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "v") (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "v"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.int 0)]
  priority := 208196
  description := "RUBI 9.4 #18"
  provenance := migrated "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:18" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#18"

end OSR.Rubi.S9_3
