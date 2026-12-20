module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_1_2_5
public import OSR.Rubi.Stated.Section1_1_2_6
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_1_3_1
public import OSR.Rubi.Stated.Section1_1_3_2
public import OSR.Rubi.Stated.Section1_1_3_3
public import OSR.Rubi.Stated.Section1_1_3_4
public import OSR.Rubi.Stated.Section1_2_1_1

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section1StatedVariantsB

open OSR OSR.Calculus

/-- `rubi1126r11` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1126r11Nondeg : CRule :=
  { Rubi.Section1_1_2_6.rubi1126r11 with
    id := Rubi.Section1_1_2_6.rubi1126r11.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_6.rubi1126r11.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1127r21` with the conditions `b ≠ 0`, `c ≠ 0` and `n + p + 1 ≠ 0`. -/
def rubi1127r21Nondeg : CRule :=
  { Rubi.Section1_1_2_7.rubi1127r21 with
    id := Rubi.Section1_1_2_7.rubi1127r21.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_7.rubi1127r21.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.var "c") (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)]
      }

/-- `rubi1127r49` with the condition `a ≠ 0`. -/
def rubi1127r49Nondeg : CRule :=
  { Rubi.Section1_1_2_7.rubi1127r49 with
    id := Rubi.Section1_1_2_7.rubi1127r49.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_7.rubi1127r49.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1128r90` with the condition `a ≠ 0`. -/
def rubi1128r90Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r90 with
    id := Rubi.Section1_1_2_8.rubi1128r90.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r90.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1128r29` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rubi1128r29Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r29 with
    id := Rubi.Section1_1_2_8.rubi1128r29.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r29.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

/-- `rubi1128r103` with the conditions `a ≠ 0` and `b ≠ 0`. -/
def rubi1128r103Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r103 with
    id := Rubi.Section1_1_2_8.rubi1128r103.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r103.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "b") (.int 0)] }

/-- `rubi1128r106` with the condition `a ≠ 0`. -/
def rubi1128r106Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r106 with
    id := Rubi.Section1_1_2_8.rubi1128r106.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r106.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1128r122` with the condition `b ≠ 0`. -/
def rubi1128r122Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r122 with
    id := Rubi.Section1_1_2_8.rubi1128r122.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r122.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1128r139` with the conditions `d ≠ 0` and `b c^2 + a d^2 ≠ 0`. -/
def rubi1128r139Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r139 with
    id := Rubi.Section1_1_2_8.rubi1128r139.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r139.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow
      (.var "d") (.int 2)))) (.int 0)] }

/-- `rubi1128r141` with the conditions `d ≠ 0`, `n + 2 p + 1 ≠ 0` and `n + 2 p + 2 ≠ 0`. -/
def rubi1128r141Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r141 with
    id := Rubi.Section1_1_2_8.rubi1128r141.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r141.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

/-- `rubi1129r116` with the conditions `c ≠ 0` and `2 p + 3 ≠ 0`. -/
def rubi1129r116Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r116 with
    id := Rubi.Section1_1_2_9.rubi1129r116.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r116.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)) (.int 0)] }

/-- `rubi1129r117` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1129r117Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r117 with
    id := Rubi.Section1_1_2_9.rubi1129r117.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r117.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1129r119` with the conditions `e ≠ 0` and `c d^2 + a e^2 ≠ 0`. -/
def rubi1129r119Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r119 with
    id := Rubi.Section1_1_2_9.rubi1129r119.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r119.conditions ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow
      (.var "e") (.int 2)))) (.int 0)] }

/-- `rubi1129r128` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi1129r128Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r128 with
    id := Rubi.Section1_1_2_9.rubi1129r128.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r128.conditions ++ [.ne (.app2 .add (.app2 .mul
      (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

/-- `rubi1129r155` with the condition `e ≠ 0`. -/
def rubi1129r155Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r155 with
    id := Rubi.Section1_1_2_9.rubi1129r155.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r155.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1132r13` with the condition `a ≠ 0`. -/
def rubi1132r13Nondeg : CRule :=
  { Rubi.Section1_1_3_2.rubi1132r13 with
    id := Rubi.Section1_1_3_2.rubi1132r13.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_3_2.rubi1132r13.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1132r15` with the condition `a ≠ 0`. -/
def rubi1132r15Nondeg : CRule :=
  { Rubi.Section1_1_3_2.rubi1132r15 with
    id := Rubi.Section1_1_3_2.rubi1132r15.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_3_2.rubi1132r15.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1132r76` with the condition `a ≠ 0`. -/
def rubi1132r76Nondeg : CRule :=
  { Rubi.Section1_1_3_2.rubi1132r76 with
    id := Rubi.Section1_1_3_2.rubi1132r76.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_3_2.rubi1132r76.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `r1133c18` with the condition `b ≠ 0`. -/
def r1133c18Nondeg : CRule :=
  { Rubi.Section1_1_3_3.r1133c18 with
    id := Rubi.Section1_1_3_3.r1133c18.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_3_3.r1133c18.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1211c17` with the condition `b^2 - 4 a c ≠ 0`. -/
def r1211c17Nondeg : CRule :=
  { Rubi.Section1_2_1_1.r1211c17 with
    id := Rubi.Section1_2_1_1.r1211c17.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_1.r1211c17.conditions ++ [.ne (.app2 .add (.pow (.var "b")
      (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))))
      (.int 0)] }

/-- `rubi1127r18` with the condition `b ≠ 0`. -/
def rubi1127r18Nondeg : CRule :=
  { Rubi.Section1_1_2_7.rubi1127r18 with
    id := Rubi.Section1_1_2_7.rubi1127r18.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_7.rubi1127r18.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1127r20` with the conditions `b ≠ 0` and `n + 2 p + 1 ≠ 0`. -/
def rubi1127r20Nondeg : CRule :=
  { Rubi.Section1_1_2_7.rubi1127r20 with
    id := Rubi.Section1_1_2_7.rubi1127r20.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_7.rubi1127r20.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

/-- `rubi1128r94` with the condition `a ≠ 0`. -/
def rubi1128r94Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r94 with
    id := Rubi.Section1_1_2_8.rubi1128r94.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r94.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1128r98` with the conditions `a ≠ 0` and `p + 1 ≠ 0`. -/
def rubi1128r98Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r98 with
    id := Rubi.Section1_1_2_8.rubi1128r98.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r98.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.app2 .add (.var "p") (.int 1)) (.int 0)] }

/-- `rubi1128r104` with the condition `a ≠ 0`. -/
def rubi1128r104Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r104 with
    id := Rubi.Section1_1_2_8.rubi1128r104.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r104.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1128r130` with the conditions `b ≠ 0` and `c ≠ 0`. -/
def rubi1128r130Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r130 with
    id := Rubi.Section1_1_2_8.rubi1128r130.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r130.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1128r138` with the condition `p + 1 ≠ 0`. -/
def rubi1128r138Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r138 with
    id := Rubi.Section1_1_2_8.rubi1128r138.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r138.conditions ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0)] }

/-- `rubi1128r140` with the conditions `d ≠ 0` and `n + 2 p + 2 ≠ 0`. -/
def rubi1128r140Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r140 with
    id := Rubi.Section1_1_2_8.rubi1128r140.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r140.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

/-- `rubi1213r31` with the conditions `c ≠ 0` and `d ≠ 0`. -/
def rubi1213r31Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1213r31 with
    id := Rubi.Section1_1_2_9.rubi1213r31.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1213r31.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "d") (.int 0)] }

/-- `rubi1129r40` with the conditions `p + 1 ≠ 0` and `c d^2 + a e^2 ≠ 0`. -/
def rubi1129r40Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r40 with
    id := Rubi.Section1_1_2_9.rubi1129r40.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r40.conditions ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- `rubi1129r118` with the conditions `p + 1 ≠ 0` and `c d^2 + a e^2 ≠ 0`. -/
def rubi1129r118Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r118 with
    id := Rubi.Section1_1_2_9.rubi1129r118.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r118.conditions ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

/-- `rubi1129r126` with the condition `c ≠ 0`. -/
def rubi1129r126Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r126 with
    id := Rubi.Section1_1_2_9.rubi1129r126.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r126.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1129r164` with the conditions `c ≠ 0`, `g ≠ 0` and `2 m - 1 ≠ 0`. -/
def rubi1129r164Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r164 with
    id := Rubi.Section1_1_2_9.rubi1129r164.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r164.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.var "g") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int
      (-1)) (.int 1))) (.int 0)] }

/-- `rubi1131r4` with the condition `a ≠ 0`. -/
def rubi1131r4Nondeg : CRule :=
  { Rubi.Section1_1_3_1.rubi1131r4 with
    id := Rubi.Section1_1_3_1.rubi1131r4.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_3_1.rubi1131r4.conditions ++ [.ne (.var "a") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi1126r11Nondeg, ruleDecl := ``rubi1126r11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_6_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1127r21Nondeg, ruleDecl := ``rubi1127r21Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0, c ≠ 0 and n + p + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_7_r21 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1127r49Nondeg, ruleDecl := ``rubi1127r49Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_7_r49 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r90Nondeg, ruleDecl := ``rubi1128r90Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r90 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r29Nondeg, ruleDecl := ``rubi1128r29Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and b ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r29 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r103Nondeg, ruleDecl := ``rubi1128r103Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions a ≠ 0 and b ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r103 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r106Nondeg, ruleDecl := ``rubi1128r106Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r106 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r122Nondeg, ruleDecl := ``rubi1128r122Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r122 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r139Nondeg, ruleDecl := ``rubi1128r139Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions d ≠ 0 and b c^2 + a d^2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r139 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r141Nondeg, ruleDecl := ``rubi1128r141Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions d ≠ 0, n + 2 p + 1 ≠ 0 and n + 2 p + 2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r141 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r116Nondeg, ruleDecl := ``rubi1129r116Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions c ≠ 0 and 2 p + 3 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r116 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r117Nondeg, ruleDecl := ``rubi1129r117Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r117 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r119Nondeg, ruleDecl := ``rubi1129r119Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions e ≠ 0 and c d^2 + a e^2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r119 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r128Nondeg, ruleDecl := ``rubi1129r128Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r128 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r155Nondeg, ruleDecl := ``rubi1129r155Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r155 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1132r13Nondeg, ruleDecl := ``rubi1132r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_3_2_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1132r15Nondeg, ruleDecl := ``rubi1132r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_3_2_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1132r76Nondeg, ruleDecl := ``rubi1132r76Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_3_2_r76 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1133c18Nondeg, ruleDecl := ``r1133c18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_3_3_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1211c17Nondeg, ruleDecl := ``r1211c17Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b^2 - 4 a c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_1_r17 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1127r18Nondeg, ruleDecl := ``rubi1127r18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_7_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1127r20Nondeg, ruleDecl := ``rubi1127r20Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and n + 2 p + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_7_r20 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r94Nondeg, ruleDecl := ``rubi1128r94Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r94 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r98Nondeg, ruleDecl := ``rubi1128r98Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and p + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r98 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r104Nondeg, ruleDecl := ``rubi1128r104Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r104 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r130Nondeg, ruleDecl := ``rubi1128r130Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions b ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r130 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r138Nondeg, ruleDecl := ``rubi1128r138Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition p + 1 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r138 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r140Nondeg, ruleDecl := ``rubi1128r140Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions d ≠ 0 and n + 2 p + 2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r140 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r31Nondeg, ruleDecl := ``rubi1213r31Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0 and d ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r31 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r40Nondeg, ruleDecl := ``rubi1129r40Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions p + 1 ≠ 0 and c d^2 + a e^2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r40 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r118Nondeg, ruleDecl := ``rubi1129r118Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions p + 1 ≠ 0 and c d^2 + a e^2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r118 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r126Nondeg, ruleDecl := ``rubi1129r126Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r126 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r164Nondeg, ruleDecl := ``rubi1129r164Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions c ≠ 0, g ≠ 0 and 2 m - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r164 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1131r4Nondeg, ruleDecl := ``rubi1131r4Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_3_1_r4 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Section1StatedVariantsB
