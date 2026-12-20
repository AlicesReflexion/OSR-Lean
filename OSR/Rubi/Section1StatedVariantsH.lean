module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_2_1_7List
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section1_2_2_7

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section1StatedVariantsH

open OSR OSR.Calculus

/-- `rubi1217r11` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1217r11Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r11 with
    id := Rubi.Section1_2_1_7List.rubi1217r11.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r11.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1217r12` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1217r12Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r12 with
    id := Rubi.Section1_2_1_7List.rubi1217r12.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r12.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1217r13` with the condition `c ≠ 0`. -/
def rubi1217r13Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r13 with
    id := Rubi.Section1_2_1_7List.rubi1217r13.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r13.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1217r14` with the condition `c ≠ 0`. -/
def rubi1217r14Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r14 with
    id := Rubi.Section1_2_1_7List.rubi1217r14.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r14.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1217r21` with the conditions `c ≠ 0` and `f ≠ 0`. -/
def rubi1217r21Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r21 with
    id := Rubi.Section1_2_1_7List.rubi1217r21.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r21.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi1217r22` with the conditions `c ≠ 0` and `f ≠ 0`. -/
def rubi1217r22Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r22 with
    id := Rubi.Section1_2_1_7List.rubi1217r22.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r22.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi1217r23` with the conditions `c ≠ 0` and `f ≠ 0`. -/
def rubi1217r23Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r23 with
    id := Rubi.Section1_2_1_7List.rubi1217r23.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r23.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi1217r24` with the conditions `c ≠ 0` and `f ≠ 0`. -/
def rubi1217r24Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r24 with
    id := Rubi.Section1_2_1_7List.rubi1217r24.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r24.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi1217r25` with the conditions `c ≠ 0` and `f ≠ 0`. -/
def rubi1217r25Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r25 with
    id := Rubi.Section1_2_1_7List.rubi1217r25.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r25.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi1217r26` with the conditions `c ≠ 0` and `f ≠ 0`. -/
def rubi1217r26Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r26 with
    id := Rubi.Section1_2_1_7List.rubi1217r26.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r26.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `r1221c26` with the condition `b ≠ 0`. -/
def r1221c26Nondeg : CRule :=
  { Rubi.Section1_2_2_1.r1221c26 with
    id := Rubi.Section1_2_2_1.r1221c26.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_1.r1221c26.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1222c3` with the condition `c ≠ 0`. -/
def r1222c3Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c3 with
    id := Rubi.Section1_2_2_2.r1222c3.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c3.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `r1222c4` with the conditions `b ≠ 0` and `p + 1 ≠ 0`. -/
def r1222c4Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c4 with
    id := Rubi.Section1_2_2_2.r1222c4.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c4.conditions ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.var "p") (.int 1)) (.int 0)] }

/-- `rubi1222r4` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def rubi1222r4Nondeg : CRule :=
  { Rubi.Section1_2_2_2.rubi1222r4 with
    id := Rubi.Section1_2_2_2.rubi1222r4.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.rubi1222r4.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

/-- `r1222c5` with the condition `b ≠ 0`. -/
def r1222c5Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c5 with
    id := Rubi.Section1_2_2_2.r1222c5.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c5.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1222c9` with the condition `c ≠ 0`. -/
def r1222c9Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c9 with
    id := Rubi.Section1_2_2_2.r1222c9.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c9.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `r1222c10` with the condition `b ≠ 0`. -/
def r1222c10Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c10 with
    id := Rubi.Section1_2_2_2.r1222c10.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c10.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1222c11` with the condition `c ≠ 0`. -/
def r1222c11Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c11 with
    id := Rubi.Section1_2_2_2.r1222c11.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c11.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `r1222c12` with the condition `b ≠ 0`. -/
def r1222c12Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c12 with
    id := Rubi.Section1_2_2_2.r1222c12.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c12.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1223r21` with the conditions `c ≠ 0`, `4 p + 1 ≠ 0` and `4 p + 3 ≠ 0`. -/
def rubi1223r21Nondeg : CRule :=
  { Rubi.Section1_2_2_3.rubi1223r21 with
    id := Rubi.Section1_2_2_3.rubi1223r21.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_3.rubi1223r21.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul
      (.int 4) (.var "p")) (.int 3)) (.int 0)] }

/-- `r1223c95` with the condition `d ≠ 0`. -/
def r1223c95Nondeg : CRule :=
  { Rubi.Section1_2_2_3.r1223c95 with
    id := Rubi.Section1_2_2_3.r1223c95.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_3.r1223c95.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi1224r39` with the condition `c ≠ 0`. -/
def rubi1224r39Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r39 with
    id := Rubi.Section1_2_2_4.rubi1224r39.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r39.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r40` with the condition `c ≠ 0`. -/
def rubi1224r40Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r40 with
    id := Rubi.Section1_2_2_4.rubi1224r40.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r40.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r41` with the condition `c ≠ 0`. -/
def rubi1224r41Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r41 with
    id := Rubi.Section1_2_2_4.rubi1224r41.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r41.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r42` with the condition `c ≠ 0`. -/
def rubi1224r42Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r42 with
    id := Rubi.Section1_2_2_4.rubi1224r42.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r42.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r43` with the condition `a ≠ 0`. -/
def rubi1224r43Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r43 with
    id := Rubi.Section1_2_2_4.rubi1224r43.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r43.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1224r44` with the condition `a ≠ 0`. -/
def rubi1224r44Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r44 with
    id := Rubi.Section1_2_2_4.rubi1224r44.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r44.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1224r45` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi1224r45Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r45 with
    id := Rubi.Section1_2_2_4.rubi1224r45.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r45.conditions ++ [.ne (.app2 .add (.app2 .add
      (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul
      (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e")
      (.int 2)))) (.int 0)] }

/-- `r1224c45` with the condition `c ≠ 0`. -/
def r1224c45Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c45 with
    id := Rubi.Section1_2_2_4.r1224c45.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c45.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `r1224c46` with the condition `c ≠ 0`. -/
def r1224c46Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c46 with
    id := Rubi.Section1_2_2_4.r1224c46.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c46.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r46` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi1224r46Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r46 with
    id := Rubi.Section1_2_2_4.rubi1224r46.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r46.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `r1224c47` with the condition `c ≠ 0`. -/
def r1224c47Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c47 with
    id := Rubi.Section1_2_2_4.r1224c47.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c47.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r48` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi1224r48Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r48 with
    id := Rubi.Section1_2_2_4.rubi1224r48.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r48.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `r1224c48` with the condition `c ≠ 0`. -/
def r1224c48Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c48 with
    id := Rubi.Section1_2_2_4.r1224c48.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c48.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r49` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi1224r49Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r49 with
    id := Rubi.Section1_2_2_4.rubi1224r49.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r49.conditions ++ [.ne (.app2 .add (.app2 .add
      (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul
      (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e")
      (.int 2)))) (.int 0)] }

/-- `r1224c49` with the condition `a ≠ 0`. -/
def r1224c49Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c49 with
    id := Rubi.Section1_2_2_4.r1224c49.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c49.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1224r50` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi1224r50Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r50 with
    id := Rubi.Section1_2_2_4.rubi1224r50.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r50.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `r1224c50` with the condition `a ≠ 0`. -/
def r1224c50Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c50 with
    id := Rubi.Section1_2_2_4.r1224c50.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c50.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `r1224c51` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def r1224c51Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c51 with
    id := Rubi.Section1_2_2_4.r1224c51.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c51.conditions ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

/-- `r1224c52` with the condition `c d^2 + a e^2 ≠ 0`. -/
def r1224c52Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c52 with
    id := Rubi.Section1_2_2_4.r1224c52.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c52.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `r1224c54` with the condition `c d^2 + a e^2 ≠ 0`. -/
def r1224c54Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c54 with
    id := Rubi.Section1_2_2_4.r1224c54.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c54.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `r1224c81` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def r1224c81Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c81 with
    id := Rubi.Section1_2_2_4.r1224c81.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c81.conditions ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

/-- `r1224c82` with the condition `c d^2 + a e^2 ≠ 0`. -/
def r1224c82Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c82 with
    id := Rubi.Section1_2_2_4.r1224c82.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c82.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `rubi1227r15` with the condition `e ≠ 0`. -/
def rubi1227r15Nondeg : CRule :=
  { Rubi.Section1_2_2_7.rubi1227r15 with
    id := Rubi.Section1_2_2_7.rubi1227r15.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_7.rubi1227r15.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `r1227c21` with the condition `e ≠ 0`. -/
def r1227c21Nondeg : CRule :=
  { Rubi.Section1_2_2_7.r1227c21 with
    id := Rubi.Section1_2_2_7.r1227c21.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_7.r1227c21.conditions ++ [.ne (.var "e") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi1217r11Nondeg, ruleDecl := ``rubi1217r11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r12Nondeg, ruleDecl := ``rubi1217r12Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r12 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r13Nondeg, ruleDecl := ``rubi1217r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r14Nondeg, ruleDecl := ``rubi1217r14Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r21Nondeg, ruleDecl := ``rubi1217r21Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r21 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r22Nondeg, ruleDecl := ``rubi1217r22Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r22 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r23Nondeg, ruleDecl := ``rubi1217r23Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r23 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r24Nondeg, ruleDecl := ``rubi1217r24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r25Nondeg, ruleDecl := ``rubi1217r25Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r25 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r26Nondeg, ruleDecl := ``rubi1217r26Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r26 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1221c26Nondeg, ruleDecl := ``r1221c26Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_1_r26 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c3Nondeg, ruleDecl := ``r1222c3Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r3 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c4Nondeg, ruleDecl := ``r1222c4Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and p + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r4 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1222r4Nondeg, ruleDecl := ``rubi1222r4Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and p + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_2_2_r4 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c5Nondeg, ruleDecl := ``r1222c5Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r5 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c9Nondeg, ruleDecl := ``r1222c9Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r9 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c10Nondeg, ruleDecl := ``r1222c10Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r10 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c11Nondeg, ruleDecl := ``r1222c11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c12Nondeg, ruleDecl := ``r1222c12Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r12 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1223r21Nondeg, ruleDecl := ``rubi1223r21Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0, 4 p + 1 ≠ 0 and 4 p + 3 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_2_3_r21 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1223c95Nondeg, ruleDecl := ``r1223c95Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_3_r95 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r39Nondeg, ruleDecl := ``rubi1224r39Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r39 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r40Nondeg, ruleDecl := ``rubi1224r40Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r40 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r41Nondeg, ruleDecl := ``rubi1224r41Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r41 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r42Nondeg, ruleDecl := ``rubi1224r42Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r42 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r43Nondeg, ruleDecl := ``rubi1224r43Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r43 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r44Nondeg, ruleDecl := ``rubi1224r44Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r44 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r45Nondeg, ruleDecl := ``rubi1224r45Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 - b d e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r45 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c45Nondeg, ruleDecl := ``r1224c45Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r45 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c46Nondeg, ruleDecl := ``r1224c46Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r46 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r46Nondeg, ruleDecl := ``rubi1224r46Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r46 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c47Nondeg, ruleDecl := ``r1224c47Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r47 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r48Nondeg, ruleDecl := ``rubi1224r48Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r48 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c48Nondeg, ruleDecl := ``r1224c48Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r48 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r49Nondeg, ruleDecl := ``rubi1224r49Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 - b d e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r49 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c49Nondeg, ruleDecl := ``r1224c49Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r49 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r50Nondeg, ruleDecl := ``rubi1224r50Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r50 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c50Nondeg, ruleDecl := ``r1224c50Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r50 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c51Nondeg, ruleDecl := ``r1224c51Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 - b d e ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r51 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c52Nondeg, ruleDecl := ``r1224c52Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r52 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c54Nondeg, ruleDecl := ``r1224c54Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r54 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c81Nondeg, ruleDecl := ``r1224c81Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 - b d e ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r81 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c82Nondeg, ruleDecl := ``r1224c82Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r82 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1227r15Nondeg, ruleDecl := ``rubi1227r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_7_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1227c21Nondeg, ruleDecl := ``r1227c21Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_7_r21 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

end OSR.Rubi.Section1StatedVariantsH
