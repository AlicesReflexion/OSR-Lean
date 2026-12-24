module

public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 2.3: rules with wider conditions

Variants of rules of this section whose conditions exclude fewer coefficients. -/

namespace OSR.Rubi.S2_3
open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 2.3 #81, for every F whose power F^(n v) is not 0. -/
def rule97_complexCoefficients : CRule where
  id := "integration.rubi_2_3_r81_complex_coefficients"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "F") (.var "v"))) (.var "n")) (.pow (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "F") (.app2 .mul (.var "n") (.var "v")))))]
  independent := ["u", "a", "F", "v", "n"]
  conditions := [.nint (.var "n"),
    .ne (.var "u") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "v") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.pow (.var "F") (.app2 .mul (.var "n") (.var "v"))) (.int 0)]
  priority := 203404
  description := "RUBI 2.3 #81"
  provenance := migrated "rubi:2 Exponentials/2.3 Miscellaneous exponentials:81" "2 Exponentials/2.3 Miscellaneous exponentials.m#81"

/-- RUBI 2.3 #99, for every discriminant with a square root other than 0. -/
def rule72_complexCoefficients : CRule where
  id := "integration.rubi_2_3_r99_complex_coefficients"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "a", "b", "F", "u0", "u1", "c"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 203380
  description := "RUBI 2.3 #99"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99" "2 Exponentials/2.3 Miscellaneous exponentials.m#99"

/-- RUBI 2.3 #100, for every discriminant with a square root other than 0. -/
def rule73_complexCoefficients : CRule where
  id := "integration.rubi_2_3_r100_complex_coefficients"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 203381
  description := "RUBI 2.3 #100"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100" "2 Exponentials/2.3 Miscellaneous exponentials.m#100"

/-- RUBI 2.3 #101, for every discriminant with a square root other than 0. -/
def rule74_complexCoefficients : CRule where
  id := "integration.rubi_2_3_r101_complex_coefficients"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "i")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "i")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "h", "i", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)]
  priority := 203382
  description := "RUBI 2.3 #101"
  provenance := migratedList "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101" "2 Exponentials/2.3 Miscellaneous exponentials.m#101"

end OSR.Rubi.S2_3
