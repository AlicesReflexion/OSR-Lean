module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 1.4.3: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S1_4_3
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 1.4.3 #83, for every quotient b/a with a square root other than 0. -/
def rule36_complexCoefficients : CRule where
  id := "integration.rubi_1_4_3_r83_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0)]
  priority := 203264
  description := "RUBI 1.4.3 #83"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:83" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#83"

/-- RUBI 1.4.3 #91, for every quotient b/a with a square root other than 0. -/
def rule45_complexCoefficients : CRule where
  id := "integration.rubi_1_4_3_r91_complex_coefficients"; legacyId := some "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["e", "f", "c", "d", "a", "b"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 6)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "e") (.int 6))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 20)) (.var "a")) (.var "b")) (.pow (.var "e") (.int 3))) (.pow (.var "f") (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 8)) (.pow (.var "a") (.int 2))) (.pow (.var "f") (.int 6)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0)]
  priority := 203272
  description := "RUBI 1.4.3 #91"
  provenance := migratedList "rubi:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions:91" "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#91"

end OSR.Rubi.S1_4_3
