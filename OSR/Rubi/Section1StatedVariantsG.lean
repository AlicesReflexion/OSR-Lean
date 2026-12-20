module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_2_4
public import OSR.Rubi.Stated.Section1_1_2_7
public import OSR.Rubi.Stated.Section1_1_2_8
public import OSR.Rubi.Stated.Section1_1_2_9
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5List
public import OSR.Rubi.Stated.Section1_2_1_7List

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section1StatedVariantsG

open OSR OSR.Calculus

/-- `rubi1112r10` with the condition `b ≠ 0`. -/
def rubi1112r10Nondeg : CRule :=
  { Rubi.Section1_1_1_2.rubi1112r10 with
    id := Rubi.Section1_1_1_2.rubi1112r10.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_2.rubi1112r10.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1112c19` with the condition `b ≠ 0`. -/
def r1112c19Nondeg : CRule :=
  { Rubi.Section1_1_1_2.r1112c19 with
    id := Rubi.Section1_1_1_2.r1112c19.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_2.r1112c19.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1112c20` with the condition `b c - a d ≠ 0`. -/
def r1112c20Nondeg : CRule :=
  { Rubi.Section1_1_1_2.r1112c20 with
    id := Rubi.Section1_1_1_2.r1112c20.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_2.r1112c20.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

/-- `r1113c13` with the condition `b c - a d ≠ 0`. -/
def r1113c13Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c13 with
    id := Rubi.Section1_1_1_3.r1113c13.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c13.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

/-- `rubi1113r15` with the condition `b c - a d ≠ 0`. -/
def rubi1113r15Nondeg : CRule :=
  { Rubi.Section1_1_1_3.rubi1113r15 with
    id := Rubi.Section1_1_1_3.rubi1113r15.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.rubi1113r15.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

/-- `r1113c16` with the condition `b c - a d ≠ 0`. -/
def r1113c16Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c16 with
    id := Rubi.Section1_1_1_3.r1113c16.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c16.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

/-- `rubi1124r26` with the condition `b ≠ 0`. -/
def rubi1124r26Nondeg : CRule :=
  { Rubi.Section1_1_2_4.rubi1124r26 with
    id := Rubi.Section1_1_2_4.rubi1124r26.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_4.rubi1124r26.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1127r45` with the conditions `n + 1 ≠ 0` and `b c^2 + a d^2 ≠ 0`. -/
def rubi1127r45Nondeg : CRule :=
  { Rubi.Section1_1_2_7.rubi1127r45 with
    id := Rubi.Section1_1_2_7.rubi1127r45.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_7.rubi1127r45.conditions ++ [.ne (.app2 .add (.var "n") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul
      (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] }

/-- `rubi1128r126` with the condition `d ≠ 0`. -/
def rubi1128r126Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r126 with
    id := Rubi.Section1_1_2_8.rubi1128r126.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r126.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi1128r129` with the condition `a ≠ 0`. -/
def rubi1128r129Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r129 with
    id := Rubi.Section1_1_2_8.rubi1128r129.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r129.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1128r150` with the condition `d ≠ 0`. -/
def rubi1128r150Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r150 with
    id := Rubi.Section1_1_2_8.rubi1128r150.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r150.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi1128r155` with the condition `d ≠ 0`. -/
def rubi1128r155Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r155 with
    id := Rubi.Section1_1_2_8.rubi1128r155.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r155.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi1128r157` with the condition `b ≠ 0`. -/
def rubi1128r157Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r157 with
    id := Rubi.Section1_1_2_8.rubi1128r157.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r157.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1128r158` with the condition `b ≠ 0`. -/
def rubi1128r158Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r158 with
    id := Rubi.Section1_1_2_8.rubi1128r158.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r158.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1128r159` with the condition `b ≠ 0`. -/
def rubi1128r159Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r159 with
    id := Rubi.Section1_1_2_8.rubi1128r159.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r159.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi1128r161` with the condition `a ≠ 0`. -/
def rubi1128r161Nondeg : CRule :=
  { Rubi.Section1_1_2_8.rubi1128r161 with
    id := Rubi.Section1_1_2_8.rubi1128r161.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_8.rubi1128r161.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1129r97` with the condition `c ≠ 0`. -/
def rubi1129r97Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r97 with
    id := Rubi.Section1_1_2_9.rubi1129r97.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r97.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1129r99` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi1129r99Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r99 with
    id := Rubi.Section1_1_2_9.rubi1129r99.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r99.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

/-- `rubi1129r102` with the condition `c ≠ 0`. -/
def rubi1129r102Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r102 with
    id := Rubi.Section1_1_2_9.rubi1129r102.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r102.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1129r103` with the condition `c ≠ 0`. -/
def rubi1129r103Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r103 with
    id := Rubi.Section1_1_2_9.rubi1129r103.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r103.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1129r104` with the condition `c f^2 + a g^2 ≠ 0`. -/
def rubi1129r104Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r104 with
    id := Rubi.Section1_1_2_9.rubi1129r104.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r104.conditions ++ [.ne (.app2 .add (.app2 .mul
      (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))
      (.int 0)] }

/-- `rubi1129r123` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1129r123Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r123 with
    id := Rubi.Section1_1_2_9.rubi1129r123.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r123.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1129r136` with the conditions `g ≠ 0` and `e ≠ 0`. -/
def rubi1129r136Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r136 with
    id := Rubi.Section1_1_2_9.rubi1129r136.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r136.conditions ++ [.ne (.var "g") (.int 0), .ne
      (.var "e") (.int 0)] }

/-- `rubi1129r156` with the conditions `e ≠ 0` and `e f - d g ≠ 0`. -/
def rubi1129r156Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r156 with
    id := Rubi.Section1_1_2_9.rubi1129r156.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r156.conditions ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "d") (.var "g")))) (.int 0)] }

/-- `rubi1129r174` with the conditions `e ≠ 0` and `e f - d g ≠ 0`. -/
def rubi1129r174Nondeg : CRule :=
  { Rubi.Section1_1_2_9.rubi1129r174 with
    id := Rubi.Section1_1_2_9.rubi1129r174.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_9.rubi1129r174.conditions ++ [.ne (.var "e") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "d") (.var "g")))) (.int 0)] }

/-- `rubi1213r40` with the condition `p + 1 ≠ 0`. -/
def rubi1213r40Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r40 with
    id := Rubi.Section1_2_1_3List.rubi1213r40.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r40.conditions ++ [.ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

/-- `rubi1213r41` with the condition `p + 1 ≠ 0`. -/
def rubi1213r41Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r41 with
    id := Rubi.Section1_2_1_3List.rubi1213r41.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r41.conditions ++ [.ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

/-- `rubi1213r44` with the condition `p + 1 ≠ 0`. -/
def rubi1213r44Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r44 with
    id := Rubi.Section1_2_1_3List.rubi1213r44.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r44.conditions ++ [.ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

/-- `rubi1213r56` with the condition `c ≠ 0`. -/
def rubi1213r56Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r56 with
    id := Rubi.Section1_2_1_3List.rubi1213r56.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r56.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1213r57` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1213r57Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r57 with
    id := Rubi.Section1_2_1_3List.rubi1213r57.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r57.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1213r62` with the condition `c ≠ 0`. -/
def rubi1213r62Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r62 with
    id := Rubi.Section1_2_1_3List.rubi1213r62.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r62.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1213r63` with the condition `c ≠ 0`. -/
def rubi1213r63Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r63 with
    id := Rubi.Section1_2_1_3List.rubi1213r63.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r63.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1213r70` with the condition `c ≠ 0`. -/
def rubi1213r70Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r70 with
    id := Rubi.Section1_2_1_3List.rubi1213r70.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r70.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1214r49` with the condition `e ≠ 0`. -/
def rubi1214r49Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r49 with
    id := Rubi.Section1_2_1_4List.rubi1214r49.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r49.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1214r50` with the condition `e ≠ 0`. -/
def rubi1214r50Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r50 with
    id := Rubi.Section1_2_1_4List.rubi1214r50.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r50.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1214r56` with the condition `c ≠ 0`. -/
def rubi1214r56Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r56 with
    id := Rubi.Section1_2_1_4List.rubi1214r56.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r56.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1214r58` with the condition `c ≠ 0`. -/
def rubi1214r58Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r58 with
    id := Rubi.Section1_2_1_4List.rubi1214r58.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r58.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1214r59` with the condition `c f^2 + a g^2 - b f g ≠ 0`. -/
def rubi1214r59Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r59 with
    id := Rubi.Section1_2_1_4List.rubi1214r59.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r59.conditions ++ [.ne (.app2 .add (.app2 .add
      (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul
      (.app2 .mul (.var "b") (.var "f")) (.var "g")))) (.app2 .mul (.var "a") (.pow (.var "g")
      (.int 2)))) (.int 0)] }

/-- `rubi1214r60` with the condition `c f^2 + a g^2 ≠ 0`. -/
def rubi1214r60Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r60 with
    id := Rubi.Section1_2_1_4List.rubi1214r60.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r60.conditions ++ [.ne (.app2 .add (.app2 .mul
      (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))))
      (.int 0)] }

/-- `rubi1214r98` with the condition `e ≠ 0`. -/
def rubi1214r98Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r98 with
    id := Rubi.Section1_2_1_4List.rubi1214r98.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r98.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1214r99` with the condition `e ≠ 0`. -/
def rubi1214r99Nondeg : CRule :=
  { Rubi.Section1_2_1_4List.rubi1214r99 with
    id := Rubi.Section1_2_1_4List.rubi1214r99.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4List.rubi1214r99.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1215r12` with the condition `f ≠ 0`. -/
def rubi1215r12Nondeg : CRule :=
  { Rubi.Section1_2_1_4.rubi1215r12 with
    id := Rubi.Section1_2_1_4.rubi1215r12.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4.rubi1215r12.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi1215r7` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1215r7Nondeg : CRule :=
  { Rubi.Section1_2_1_5List.rubi1215r7 with
    id := Rubi.Section1_2_1_5List.rubi1215r7.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_5List.rubi1215r7.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1217r9` with the condition `c ≠ 0`. -/
def rubi1217r9Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r9 with
    id := Rubi.Section1_2_1_7List.rubi1217r9.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r9.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1217r10` with the condition `c ≠ 0`. -/
def rubi1217r10Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r10 with
    id := Rubi.Section1_2_1_7List.rubi1217r10.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r10.conditions ++ [.ne (.var "c") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi1112r10Nondeg, ruleDecl := ``rubi1112r10Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_1_2_r10 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1112c19Nondeg, ruleDecl := ``r1112c19Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_2_r19 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1112c20Nondeg, ruleDecl := ``r1112c20Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b c - a d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_2_r20 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c13Nondeg, ruleDecl := ``r1113c13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b c - a d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1113r15Nondeg, ruleDecl := ``rubi1113r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b c - a d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_1_3_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c16Nondeg, ruleDecl := ``r1113c16Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b c - a d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r16 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1124r26Nondeg, ruleDecl := ``rubi1124r26Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_4_r26 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1127r45Nondeg, ruleDecl := ``rubi1127r45Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions n + 1 ≠ 0 and b c^2 + a d^2 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_7_r45 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r126Nondeg, ruleDecl := ``rubi1128r126Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r126 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r129Nondeg, ruleDecl := ``rubi1128r129Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r129 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r150Nondeg, ruleDecl := ``rubi1128r150Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r150 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r155Nondeg, ruleDecl := ``rubi1128r155Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r155 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r157Nondeg, ruleDecl := ``rubi1128r157Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r157 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r158Nondeg, ruleDecl := ``rubi1128r158Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r158 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r159Nondeg, ruleDecl := ``rubi1128r159Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r159 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1128r161Nondeg, ruleDecl := ``rubi1128r161Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_8_r161 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r97Nondeg, ruleDecl := ``rubi1129r97Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r97 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r99Nondeg, ruleDecl := ``rubi1129r99Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r99 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r102Nondeg, ruleDecl := ``rubi1129r102Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r102 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r103Nondeg, ruleDecl := ``rubi1129r103Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r103 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r104Nondeg, ruleDecl := ``rubi1129r104Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the condition c f^2 + a g^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r104 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r123Nondeg, ruleDecl := ``rubi1129r123Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r123 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r136Nondeg, ruleDecl := ``rubi1129r136Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions g ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r136 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r156Nondeg, ruleDecl := ``rubi1129r156Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions e ≠ 0 and e f - d g ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r156 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1129r174Nondeg, ruleDecl := ``rubi1129r174Nondeg, proofs := [], unproved :=
    [.real, .complex],
    findings := ["strengthened: the conditions e ≠ 0 and e f - d g ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_2_9_r174 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r40Nondeg, ruleDecl := ``rubi1213r40Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition p + 1 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r40 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r41Nondeg, ruleDecl := ``rubi1213r41Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition p + 1 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r41 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r44Nondeg, ruleDecl := ``rubi1213r44Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition p + 1 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r44 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r56Nondeg, ruleDecl := ``rubi1213r56Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r56 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r57Nondeg, ruleDecl := ``rubi1213r57Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r57 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r62Nondeg, ruleDecl := ``rubi1213r62Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r62 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r63Nondeg, ruleDecl := ``rubi1213r63Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r63 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r70Nondeg, ruleDecl := ``rubi1213r70Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r70 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r49Nondeg, ruleDecl := ``rubi1214r49Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r49 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r50Nondeg, ruleDecl := ``rubi1214r50Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r50 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r56Nondeg, ruleDecl := ``rubi1214r56Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r56 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r58Nondeg, ruleDecl := ``rubi1214r58Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r58 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r59Nondeg, ruleDecl := ``rubi1214r59Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c f^2 + a g^2 - b f g ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r59 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r60Nondeg, ruleDecl := ``rubi1214r60Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c f^2 + a g^2 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r60 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r98Nondeg, ruleDecl := ``rubi1214r98Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r98 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1214r99Nondeg, ruleDecl := ``rubi1214r99Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_4_r99 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1215r12Nondeg, ruleDecl := ``rubi1215r12Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_5_r12 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1215r7Nondeg, ruleDecl := ``rubi1215r7Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_5_r7 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r9Nondeg, ruleDecl := ``rubi1217r9Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r9 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r10Nondeg, ruleDecl := ``rubi1217r10Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r10 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> decide

end OSR.Rubi.Section1StatedVariantsG
