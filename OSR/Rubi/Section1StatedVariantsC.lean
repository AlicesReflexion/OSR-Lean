module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_2_1_2
public import OSR.Rubi.Stated.Section1_2_1_3List
public import OSR.Rubi.Stated.Section1_2_1_4
public import OSR.Rubi.Stated.Section1_2_1_4List
public import OSR.Rubi.Stated.Section1_2_1_5
public import OSR.Rubi.Stated.Section1_2_1_7List
public import OSR.Rubi.Stated.Section1_2_2_1
public import OSR.Rubi.Stated.Section1_2_2_2
public import OSR.Rubi.Stated.Section1_2_2_3
public import OSR.Rubi.Stated.Section1_2_2_4
public import OSR.Rubi.Stated.Section1_2_3_1
public import OSR.Rubi.Stated.Section1_2_3_2
public import OSR.Rubi.Stated.Section1_2_3_3
public import OSR.Rubi.Stated.Section1_2_3_4
public import OSR.Rubi.Stated.Section1_3_1
public import OSR.Rubi.Stated.Section1_4_1

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section1StatedVariantsC

open OSR OSR.Calculus

/-- `rubi1213r30` with the condition `2 c d - b e ≠ 0`. -/
def rubi1213r30Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r30 with
    id := Rubi.Section1_2_1_3List.rubi1213r30.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r30.conditions ++ [.ne (.app2 .add (.app2 .mul
      (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b")
      (.var "e")))) (.int 0)] }

/-- `rubi1213r43` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1213r43Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r43 with
    id := Rubi.Section1_2_1_3List.rubi1213r43.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r43.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1213r45` with the condition `p + 1 ≠ 0`. -/
def rubi1213r45Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r45 with
    id := Rubi.Section1_2_1_3List.rubi1213r45.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r45.conditions ++ [.ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

/-- `rubi1213r49` with the condition `e ≠ 0`. -/
def rubi1213r49Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r49 with
    id := Rubi.Section1_2_1_3List.rubi1213r49.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r49.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1213r71` with the condition `c ≠ 0`. -/
def rubi1213r71Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r71 with
    id := Rubi.Section1_2_1_3List.rubi1213r71.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r71.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1213r81` with the condition `e ≠ 0`. -/
def rubi1213r81Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r81 with
    id := Rubi.Section1_2_1_3List.rubi1213r81.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r81.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1216r20` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1216r20Nondeg : CRule :=
  { Rubi.Section1_2_1_5.rubi1216r20 with
    id := Rubi.Section1_2_1_5.rubi1216r20.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_5.rubi1216r20.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1217r18` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1217r18Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r18 with
    id := Rubi.Section1_2_1_7List.rubi1217r18.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r18.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `r1222c18` with the conditions `c ≠ 0`, `m + 4 p + 1 ≠ 0` and `m + 4 p - 1 ≠ 0`. -/
def r1222c18Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c18 with
    id := Rubi.Section1_2_2_2.r1222c18.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c18.conditions ++ [.ne (.var "c") (.int 0), .ne (.app2
      .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0), .ne (.app2
      .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int
      1))) (.int 0)] }

/-- `r1222c23` with the condition `a ≠ 0`. -/
def r1222c23Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c23 with
    id := Rubi.Section1_2_2_2.r1222c23.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c23.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1222r9` with the conditions `c ≠ 0`, `m + 4 p + 1 ≠ 0` and `m + 4 p - 1 ≠ 0`. -/
def rubi1222r9Nondeg : CRule :=
  { Rubi.Section1_2_2_2.rubi1222r9 with
    id := Rubi.Section1_2_2_2.rubi1222r9.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.rubi1222r9.conditions ++ [.ne (.var "c") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0), .ne
      (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1))
      (.int 1))) (.int 0)] }

/-- `r1212c22` with the condition `c ≠ 0`. -/
def r1212c22Nondeg : CRule :=
  { Rubi.Section1_2_1_2.r1212c22 with
    id := Rubi.Section1_2_1_2.r1212c22.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_2.r1212c22.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1213r48` with the condition `e ≠ 0`. -/
def rubi1213r48Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r48 with
    id := Rubi.Section1_2_1_3List.rubi1213r48.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r48.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1213r82` with the condition `e ≠ 0`. -/
def rubi1213r82Nondeg : CRule :=
  { Rubi.Section1_2_1_3List.rubi1213r82 with
    id := Rubi.Section1_2_1_3List.rubi1213r82.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_3List.rubi1213r82.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1215r10` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1215r10Nondeg : CRule :=
  { Rubi.Section1_2_1_4.rubi1215r10 with
    id := Rubi.Section1_2_1_4.rubi1215r10.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_4.rubi1215r10.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `rubi1217r17` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1217r17Nondeg : CRule :=
  { Rubi.Section1_2_1_7List.rubi1217r17 with
    id := Rubi.Section1_2_1_7List.rubi1217r17.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_1_7List.rubi1217r17.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `r1222c24` with the condition `c ≠ 0`. -/
def r1222c24Nondeg : CRule :=
  { Rubi.Section1_2_2_2.r1222c24 with
    id := Rubi.Section1_2_2_2.r1222c24.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.r1222c24.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1222r14` with the condition `a ≠ 0`. -/
def rubi1222r14Nondeg : CRule :=
  { Rubi.Section1_2_2_2.rubi1222r14 with
    id := Rubi.Section1_2_2_2.rubi1222r14.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_2.rubi1222r14.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1223r23` with the condition `a ≠ 0`. -/
def rubi1223r23Nondeg : CRule :=
  { Rubi.Section1_2_2_3.rubi1223r23 with
    id := Rubi.Section1_2_2_3.rubi1223r23.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_3.rubi1223r23.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1223r33` with the condition `e ≠ 0`. -/
def rubi1223r33Nondeg : CRule :=
  { Rubi.Section1_2_2_3.rubi1223r33 with
    id := Rubi.Section1_2_2_3.rubi1223r33.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_3.rubi1223r33.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1224r30` with the condition `a ≠ 0`. -/
def rubi1224r30Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r30 with
    id := Rubi.Section1_2_2_4.rubi1224r30.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r30.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `r1224c78` with the condition `d ≠ 0`. -/
def r1224c78Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c78 with
    id := Rubi.Section1_2_2_4.r1224c78.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c78.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi1223r24` with the condition `a ≠ 0`. -/
def rubi1223r24Nondeg : CRule :=
  { Rubi.Section1_2_2_3.rubi1223r24 with
    id := Rubi.Section1_2_2_3.rubi1223r24.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_3.rubi1223r24.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1224r28` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi1224r28Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r28 with
    id := Rubi.Section1_2_2_4.rubi1224r28.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r28.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

/-- `r1224c79` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def r1224c79Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c79 with
    id := Rubi.Section1_2_2_4.r1224c79.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c79.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

/-- `rubi1223r32` with the condition `e ≠ 0`. -/
def rubi1223r32Nondeg : CRule :=
  { Rubi.Section1_2_2_3.rubi1223r32 with
    id := Rubi.Section1_2_2_3.rubi1223r32.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_3.rubi1223r32.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi1224r26` with the condition `c ≠ 0`. -/
def rubi1224r26Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r26 with
    id := Rubi.Section1_2_2_4.rubi1224r26.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r26.conditions ++ [.ne (.var "c") (.int 0)] }

/-- `rubi1224r29` with the condition `a ≠ 0`. -/
def rubi1224r29Nondeg : CRule :=
  { Rubi.Section1_2_2_4.rubi1224r29 with
    id := Rubi.Section1_2_2_4.rubi1224r29.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.rubi1224r29.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `r1224c77` with the condition `d ≠ 0`. -/
def r1224c77Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c77 with
    id := Rubi.Section1_2_2_4.r1224c77.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c77.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `r1224c80` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def r1224c80Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c80 with
    id := Rubi.Section1_2_2_4.r1224c80.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c80.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

/-- `r1224c83` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def r1224c83Nondeg : CRule :=
  { Rubi.Section1_2_2_4.r1224c83 with
    id := Rubi.Section1_2_2_4.r1224c83.id ++ "_nondegenerate"
    conditions := Rubi.Section1_2_2_4.r1224c83.conditions ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi1213r30Nondeg, ruleDecl := ``rubi1213r30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition 2 c d - b e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r43Nondeg, ruleDecl := ``rubi1213r43Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r43 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r45Nondeg, ruleDecl := ``rubi1213r45Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition p + 1 ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r45 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r49Nondeg, ruleDecl := ``rubi1213r49Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r49 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r71Nondeg, ruleDecl := ``rubi1213r71Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r71 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r81Nondeg, ruleDecl := ``rubi1213r81Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r81 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1216r20Nondeg, ruleDecl := ``rubi1216r20Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_6_r20 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r18Nondeg, ruleDecl := ``rubi1217r18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c18Nondeg, ruleDecl := ``r1222c18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0, m + 4 p + 1 ≠ 0 and m + 4 p - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c23Nondeg, ruleDecl := ``r1222c23Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r23 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1222r9Nondeg, ruleDecl := ``rubi1222r9Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions c ≠ 0, m + 4 p + 1 ≠ 0 and m + 4 p - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_2_2_r9 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1212c22Nondeg, ruleDecl := ``r1212c22Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_1_2_r22 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r48Nondeg, ruleDecl := ``rubi1213r48Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r48 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1213r82Nondeg, ruleDecl := ``rubi1213r82Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_1_3_r82 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1215r10Nondeg, ruleDecl := ``rubi1215r10Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_5_r10 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1217r17Nondeg, ruleDecl := ``rubi1217r17Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_1_7_r17 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1222c24Nondeg, ruleDecl := ``r1222c24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_2_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1222r14Nondeg, ruleDecl := ``rubi1222r14Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_2_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1223r23Nondeg, ruleDecl := ``rubi1223r23Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_3_r23 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1223r33Nondeg, ruleDecl := ``rubi1223r33Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_3_r33 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r30Nondeg, ruleDecl := ``rubi1224r30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c78Nondeg, ruleDecl := ``r1224c78Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r78 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1223r24Nondeg, ruleDecl := ``rubi1223r24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_3_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r28Nondeg, ruleDecl := ``rubi1224r28Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and c ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r28 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c79Nondeg, ruleDecl := ``r1224c79Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r79 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1223r32Nondeg, ruleDecl := ``rubi1223r32Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_3_r32 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r26Nondeg, ruleDecl := ``rubi1224r26Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r26 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1224r29Nondeg, ruleDecl := ``rubi1224r29Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_2_2_4_r29 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c77Nondeg, ruleDecl := ``r1224c77Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r77 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c80Nondeg, ruleDecl := ``r1224c80Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and e ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r80 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1224c83Nondeg, ruleDecl := ``r1224c83Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition c d^2 + a e^2 - b d e ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_2_2_4_r83 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

end OSR.Rubi.Section1StatedVariantsC
