module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section4_1_0_1
public import OSR.Rubi.Stated.Section4_1_0_2
public import OSR.Rubi.Stated.Section4_1_0_3
public import OSR.Rubi.Stated.Section4_1_12
public import OSR.Rubi.Stated.Section4_1_1_1
public import OSR.Rubi.Stated.Section4_1_1_2
public import OSR.Rubi.Stated.Section4_1_1_3
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_2_3
public import OSR.Rubi.Stated.Section4_1_3_1
public import OSR.Rubi.Stated.Section4_1_4_1
public import OSR.Rubi.Stated.Section4_1_4_2
public import OSR.Rubi.Stated.Section4_1_5
public import OSR.Rubi.Stated.Section4_3_10
public import OSR.Rubi.Stated.Section4_3_1_1
public import OSR.Rubi.Stated.Section4_3_1_2
public import OSR.Rubi.Stated.Section4_3_2_1
public import OSR.Rubi.Stated.Section4_3_3_1
public import OSR.Rubi.Stated.Section4_3_4_2
public import OSR.Rubi.Stated.Section4_5_1_1
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_1_3
public import OSR.Rubi.Stated.Section4_5_1_4
public import OSR.Rubi.Stated.Section4_5_3_1
public import OSR.Rubi.Stated.Section4_5_4_1
public import OSR.Rubi.Stated.Section4_5_4_2
public import OSR.Rubi.Stated.Section4_7_7
public import OSR.Rubi.Stated.Section4_7_8

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section4StatedVariants

open OSR OSR.Calculus

/-- `rubi4101r18` with the condition `f ≠ 0`. -/
def rubi4101r18Nondeg : CRule :=
  { Rubi.Section4_1_0_1.rubi4101r18 with
    id := Rubi.Section4_1_0_1.rubi4101r18.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_1.rubi4101r18.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4102r7` with the condition `f ≠ 0`. -/
def rubi4102r7Nondeg : CRule :=
  { Rubi.Section4_1_0_2.rubi4102r7 with
    id := Rubi.Section4_1_0_2.rubi4102r7.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_2.rubi4102r7.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r16` with the condition `f ≠ 0`. -/
def rubi4112r16Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r16 with
    id := Rubi.Section4_1_1_2.rubi4112r16.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r16.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4121r21` with the condition `f ≠ 0`. -/
def rubi4121r21Nondeg : CRule :=
  { Rubi.Section4_1_2_1.rubi4121r21 with
    id := Rubi.Section4_1_2_1.rubi4121r21.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_1.rubi4121r21.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4122r63` with the conditions `b ≠ 0` and `f ≠ 0`. -/
def rubi4122r63Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r63 with
    id := Rubi.Section4_1_2_2.rubi4122r63.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r63.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi4310r6` with the condition `f ≠ 0`. -/
def rubi4310r6Nondeg : CRule :=
  { Rubi.Section4_3_10.rubi4310r6 with
    id := Rubi.Section4_3_10.rubi4310r6.id ++ "_nondegenerate"
    conditions := Rubi.Section4_3_10.rubi4310r6.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r10` with the condition `f ≠ 0`. -/
def rubi4512r10Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r10 with
    id := Rubi.Section4_5_1_2.rubi4512r10.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r10.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r25` with the condition `f ≠ 0`. -/
def rubi4512r25Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r25 with
    id := Rubi.Section4_5_1_2.rubi4512r25.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r25.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r31` with the condition `f ≠ 0`. -/
def rubi4512r31Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r31 with
    id := Rubi.Section4_5_1_2.rubi4512r31.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r31.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r61` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi4512r61Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r61 with
    id := Rubi.Section4_5_1_2.rubi4512r61.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r61.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi4542r29` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi4542r29Nondeg : CRule :=
  { Rubi.Section4_5_4_2.rubi4542r29 with
    id := Rubi.Section4_5_4_2.rubi4542r29.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_2.rubi4542r29.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi477r7` with the condition `e ≠ 0`. -/
def rubi477r7Nondeg : CRule :=
  { Rubi.Section4_7_7.rubi477r7 with
    id := Rubi.Section4_7_7.rubi477r7.id ++ "_nondegenerate"
    conditions := Rubi.Section4_7_7.rubi477r7.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi4101r19` with the condition `f ≠ 0`. -/
def rubi4101r19Nondeg : CRule :=
  { Rubi.Section4_1_0_1.rubi4101r19 with
    id := Rubi.Section4_1_0_1.rubi4101r19.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_1.rubi4101r19.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4102r3` with the condition `f ≠ 0`. -/
def rubi4102r3Nondeg : CRule :=
  { Rubi.Section4_1_0_2.rubi4102r3 with
    id := Rubi.Section4_1_0_2.rubi4102r3.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_2.rubi4102r3.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4102r8` with the conditions `f ≠ 0` and `m ≠ 0`. -/
def rubi4102r8Nondeg : CRule :=
  { Rubi.Section4_1_0_2.rubi4102r8 with
    id := Rubi.Section4_1_0_2.rubi4102r8.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_2.rubi4102r8.conditions ++ [.ne (.var "f") (.int 0), .ne (.var
      "m") (.int 0)] }

/-- `rubi4103r5` with the condition `f ≠ 0`. -/
def rubi4103r5Nondeg : CRule :=
  { Rubi.Section4_1_0_3.rubi4103r5 with
    id := Rubi.Section4_1_0_3.rubi4103r5.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_3.rubi4103r5.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r29` with the conditions `b ≠ 0` and `f ≠ 0`. -/
def rubi4112r29Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r29 with
    id := Rubi.Section4_1_1_2.rubi4112r29.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r29.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi4122r20` with the condition `f ≠ 0`. -/
def rubi4122r20Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r20 with
    id := Rubi.Section4_1_2_2.rubi4122r20.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r20.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4511r2` with the condition `d ≠ 0`. -/
def rubi4511r2Nondeg : CRule :=
  { Rubi.Section4_5_1_1.rubi4511r2 with
    id := Rubi.Section4_5_1_1.rubi4511r2.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_1.rubi4511r2.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi4512r11` with the condition `f ≠ 0`. -/
def rubi4512r11Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r11 with
    id := Rubi.Section4_5_1_2.rubi4512r11.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r11.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r27` with the conditions `f ≠ 0` and `n ≠ 0`. -/
def rubi4512r27Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r27 with
    id := Rubi.Section4_5_1_2.rubi4512r27.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r27.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.var "n") (.int 0)] }

/-- `rubi4512r32` with the condition `f ≠ 0`. -/
def rubi4512r32Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r32 with
    id := Rubi.Section4_5_1_2.rubi4512r32.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r32.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r56` with the conditions `f ≠ 0` and `m + n - 1 ≠ 0`. -/
def rubi4512r56Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r56 with
    id := Rubi.Section4_5_1_2.rubi4512r56.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r56.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)]
      }

/-- `rubi4512r79` with the conditions `b ≠ 0`, `f ≠ 0` and `m + n - 1 ≠ 0`. -/
def rubi4512r79Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r79 with
    id := Rubi.Section4_5_1_2.rubi4512r79.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r79.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int
      (-1)) (.int 1))) (.int 0)] }

/-- `rubi4514r4` with the condition `d ≠ 0`. -/
def rubi4514r4Nondeg : CRule :=
  { Rubi.Section4_5_1_4.rubi4514r4 with
    id := Rubi.Section4_5_1_4.rubi4514r4.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_4.rubi4514r4.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi4542r7` with the condition `f ≠ 0`. -/
def rubi4542r7Nondeg : CRule :=
  { Rubi.Section4_5_4_2.rubi4542r7 with
    id := Rubi.Section4_5_4_2.rubi4542r7.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_2.rubi4542r7.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4542r30` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi4542r30Nondeg : CRule :=
  { Rubi.Section4_5_4_2.rubi4542r30 with
    id := Rubi.Section4_5_4_2.rubi4542r30.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_2.rubi4542r30.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi477r8` with the condition `e ≠ 0`. -/
def rubi477r8Nondeg : CRule :=
  { Rubi.Section4_7_7.rubi477r8 with
    id := Rubi.Section4_7_7.rubi477r8.id ++ "_nondegenerate"
    conditions := Rubi.Section4_7_7.rubi477r8.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi4101r15` with the condition `f ≠ 0`. -/
def rubi4101r15Nondeg : CRule :=
  { Rubi.Section4_1_0_1.rubi4101r15 with
    id := Rubi.Section4_1_0_1.rubi4101r15.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_1.rubi4101r15.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4101r20` with the condition `f ≠ 0`. -/
def rubi4101r20Nondeg : CRule :=
  { Rubi.Section4_1_0_1.rubi4101r20 with
    id := Rubi.Section4_1_0_1.rubi4101r20.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_1.rubi4101r20.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4102r4` with the condition `f ≠ 0`. -/
def rubi4102r4Nondeg : CRule :=
  { Rubi.Section4_1_0_2.rubi4102r4 with
    id := Rubi.Section4_1_0_2.rubi4102r4.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_2.rubi4102r4.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4103r6` with the condition `f ≠ 0`. -/
def rubi4103r6Nondeg : CRule :=
  { Rubi.Section4_1_0_3.rubi4103r6 with
    id := Rubi.Section4_1_0_3.rubi4103r6.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_3.rubi4103r6.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r5` with the conditions `f ≠ 0` and `m ≠ 0`. -/
def rubi4112r5Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r5 with
    id := Rubi.Section4_1_1_2.rubi4112r5.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r5.conditions ++ [.ne (.var "f") (.int 0), .ne (.var
      "m") (.int 0)] }

/-- `rubi4112r13` with the condition `f ≠ 0`. -/
def rubi4112r13Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r13 with
    id := Rubi.Section4_1_1_2.rubi4112r13.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r13.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r30` with the condition `f ≠ 0`. -/
def rubi4112r30Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r30 with
    id := Rubi.Section4_1_1_2.rubi4112r30.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r30.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4122r24` with the condition `f ≠ 0`. -/
def rubi4122r24Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r24 with
    id := Rubi.Section4_1_2_2.rubi4122r24.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r24.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4122r32` with the condition `f ≠ 0`. -/
def rubi4122r32Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r32 with
    id := Rubi.Section4_1_2_2.rubi4122r32.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r32.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4311r2` with the condition `d ≠ 0`. -/
def rubi4311r2Nondeg : CRule :=
  { Rubi.Section4_3_1_1.rubi4311r2 with
    id := Rubi.Section4_3_1_1.rubi4311r2.id ++ "_nondegenerate"
    conditions := Rubi.Section4_3_1_1.rubi4311r2.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi4512r13` with the condition `f ≠ 0`. -/
def rubi4512r13Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r13 with
    id := Rubi.Section4_5_1_2.rubi4512r13.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r13.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r28` with the condition `f ≠ 0`. -/
def rubi4512r28Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r28 with
    id := Rubi.Section4_5_1_2.rubi4512r28.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r28.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r33` with the condition `f ≠ 0`. -/
def rubi4512r33Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r33 with
    id := Rubi.Section4_5_1_2.rubi4512r33.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r33.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4531r31` with the conditions `f ≠ 0` and `m + n ≠ 0`. -/
def rubi4531r31Nondeg : CRule :=
  { Rubi.Section4_5_3_1.rubi4531r31 with
    id := Rubi.Section4_5_3_1.rubi4531r31.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_3_1.rubi4531r31.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.var "n")) (.int 0)] }

/-- `rubi4531r38` with the conditions `b ≠ 0` and `f ≠ 0`. -/
def rubi4531r38Nondeg : CRule :=
  { Rubi.Section4_5_3_1.rubi4531r38 with
    id := Rubi.Section4_5_3_1.rubi4531r38.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_3_1.rubi4531r38.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi4542r8` with the condition `f ≠ 0`. -/
def rubi4542r8Nondeg : CRule :=
  { Rubi.Section4_5_4_2.rubi4542r8 with
    id := Rubi.Section4_5_4_2.rubi4542r8.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_2.rubi4542r8.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi477r15` with the condition `e ≠ 0`. -/
def rubi477r15Nondeg : CRule :=
  { Rubi.Section4_7_7.rubi477r15 with
    id := Rubi.Section4_7_7.rubi477r15.id ++ "_nondegenerate"
    conditions := Rubi.Section4_7_7.rubi477r15.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi4101r16` with the conditions `f ≠ 0` and `m - n ≠ 0`. -/
def rubi4101r16Nondeg : CRule :=
  { Rubi.Section4_1_0_1.rubi4101r16 with
    id := Rubi.Section4_1_0_1.rubi4101r16.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_1.rubi4101r16.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)] }

/-- `rubi4112r6` with the condition `f ≠ 0`. -/
def rubi4112r6Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r6 with
    id := Rubi.Section4_1_1_2.rubi4112r6.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r6.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4122r14` with the conditions `f ≠ 0` and `m + n + p ≠ 0`. -/
def rubi4122r14Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r14 with
    id := Rubi.Section4_1_2_2.rubi4122r14.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r14.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 0)] }

/-- `rubi4122r27` with the condition `f ≠ 0`. -/
def rubi4122r27Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r27 with
    id := Rubi.Section4_1_2_2.rubi4122r27.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r27.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r34` with the condition `f ≠ 0`. -/
def rubi4512r34Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r34 with
    id := Rubi.Section4_5_1_2.rubi4512r34.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r34.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r44` with the condition `f ≠ 0`. -/
def rubi4512r44Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r44 with
    id := Rubi.Section4_5_1_2.rubi4512r44.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r44.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4541r17` with the conditions `f ≠ 0` and `m + 1 ≠ 0`. -/
def rubi4541r17Nondeg : CRule :=
  { Rubi.Section4_5_4_1.rubi4541r17 with
    id := Rubi.Section4_5_4_1.rubi4541r17.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_1.rubi4541r17.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.var "m") (.int 1)) (.int 0)] }

/-- `rubi4542r13` with the condition `f ≠ 0`. -/
def rubi4542r13Nondeg : CRule :=
  { Rubi.Section4_5_4_2.rubi4542r13 with
    id := Rubi.Section4_5_4_2.rubi4542r13.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_2.rubi4542r13.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4101r17` with the condition `f ≠ 0`. -/
def rubi4101r17Nondeg : CRule :=
  { Rubi.Section4_1_0_1.rubi4101r17 with
    id := Rubi.Section4_1_0_1.rubi4101r17.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_1.rubi4101r17.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4102r6` with the condition `f ≠ 0`. -/
def rubi4102r6Nondeg : CRule :=
  { Rubi.Section4_1_0_2.rubi4102r6 with
    id := Rubi.Section4_1_0_2.rubi4102r6.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_0_2.rubi4102r6.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r8` with the condition `f ≠ 0`. -/
def rubi4112r8Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r8 with
    id := Rubi.Section4_1_1_2.rubi4112r8.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r8.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r15` with the condition `f ≠ 0`. -/
def rubi4112r15Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r15 with
    id := Rubi.Section4_1_1_2.rubi4112r15.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r15.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4121r11` with the condition `f ≠ 0`. -/
def rubi4121r11Nondeg : CRule :=
  { Rubi.Section4_1_2_1.rubi4121r11 with
    id := Rubi.Section4_1_2_1.rubi4121r11.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_1.rubi4121r11.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4122r62` with the conditions `a ≠ 0`, `f ≠ 0` and `b ≠ 0`. -/
def rubi4122r62Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r62 with
    id := Rubi.Section4_1_2_2.rubi4122r62.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r62.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "b") (.int 0)] }

/-- `rubi4512r24` with the condition `f ≠ 0`. -/
def rubi4512r24Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r24 with
    id := Rubi.Section4_5_1_2.rubi4512r24.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r24.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r47` with the condition `f ≠ 0`. -/
def rubi4512r47Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r47 with
    id := Rubi.Section4_5_1_2.rubi4512r47.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r47.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4531r13` with the condition `f ≠ 0`. -/
def rubi4531r13Nondeg : CRule :=
  { Rubi.Section4_5_3_1.rubi4531r13 with
    id := Rubi.Section4_5_3_1.rubi4531r13.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_3_1.rubi4531r13.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4542r14` with the condition `f ≠ 0`. -/
def rubi4542r14Nondeg : CRule :=
  { Rubi.Section4_5_4_2.rubi4542r14 with
    id := Rubi.Section4_5_4_2.rubi4542r14.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_4_2.rubi4542r14.conditions ++ [.ne (.var "f") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi4101r18Nondeg, ruleDecl := ``rubi4101r18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_1_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4102r7Nondeg, ruleDecl := ``rubi4102r7Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_2_r7 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r16Nondeg, ruleDecl := ``rubi4112r16Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r16 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4121r21Nondeg, ruleDecl := ``rubi4121r21Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_1_r21 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r63Nondeg, ruleDecl := ``rubi4122r63Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r63 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4310r6Nondeg, ruleDecl := ``rubi4310r6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_3_10_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r10Nondeg, ruleDecl := ``rubi4512r10Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r10 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r25Nondeg, ruleDecl := ``rubi4512r25Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r25 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r31Nondeg, ruleDecl := ``rubi4512r31Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r31 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r61Nondeg, ruleDecl := ``rubi4512r61Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r61 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4542r29Nondeg, ruleDecl := ``rubi4542r29Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_4_2_r29 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi477r7Nondeg, ruleDecl := ``rubi477r7Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_7_7_r7 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4101r19Nondeg, ruleDecl := ``rubi4101r19Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_1_r19 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4102r3Nondeg, ruleDecl := ``rubi4102r3Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_2_r3 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4102r8Nondeg, ruleDecl := ``rubi4102r8Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_0_2_r8 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4103r5Nondeg, ruleDecl := ``rubi4103r5Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_3_r5 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r29Nondeg, ruleDecl := ``rubi4112r29Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r29 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r20Nondeg, ruleDecl := ``rubi4122r20Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r20 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4511r2Nondeg, ruleDecl := ``rubi4511r2Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_1_r2 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r11Nondeg, ruleDecl := ``rubi4512r11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r27Nondeg, ruleDecl := ``rubi4512r27Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and n ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r27 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r32Nondeg, ruleDecl := ``rubi4512r32Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r32 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r56Nondeg, ruleDecl := ``rubi4512r56Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m + n - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r56 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r79Nondeg, ruleDecl := ``rubi4512r79Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0, f ≠ 0 and m + n - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r79 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4514r4Nondeg, ruleDecl := ``rubi4514r4Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_4_r4 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4542r7Nondeg, ruleDecl := ``rubi4542r7Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_4_2_r7 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4542r30Nondeg, ruleDecl := ``rubi4542r30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_4_2_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi477r8Nondeg, ruleDecl := ``rubi477r8Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_7_7_r8 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4101r15Nondeg, ruleDecl := ``rubi4101r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_1_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4101r20Nondeg, ruleDecl := ``rubi4101r20Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_1_r20 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4102r4Nondeg, ruleDecl := ``rubi4102r4Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_2_r4 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4103r6Nondeg, ruleDecl := ``rubi4103r6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_3_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r5Nondeg, ruleDecl := ``rubi4112r5Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r5 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r13Nondeg, ruleDecl := ``rubi4112r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r30Nondeg, ruleDecl := ``rubi4112r30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r24Nondeg, ruleDecl := ``rubi4122r24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r32Nondeg, ruleDecl := ``rubi4122r32Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r32 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4311r2Nondeg, ruleDecl := ``rubi4311r2Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_3_1_1_r2 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r13Nondeg, ruleDecl := ``rubi4512r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r28Nondeg, ruleDecl := ``rubi4512r28Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r28 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r33Nondeg, ruleDecl := ``rubi4512r33Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r33 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4531r31Nondeg, ruleDecl := ``rubi4531r31Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m + n ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_3_1_r31 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4531r38Nondeg, ruleDecl := ``rubi4531r38Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_3_1_r38 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4542r8Nondeg, ruleDecl := ``rubi4542r8Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_4_2_r8 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi477r15Nondeg, ruleDecl := ``rubi477r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_7_7_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4101r16Nondeg, ruleDecl := ``rubi4101r16Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m - n ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_0_1_r16 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r6Nondeg, ruleDecl := ``rubi4112r6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r14Nondeg, ruleDecl := ``rubi4122r14Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m + n + p ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r27Nondeg, ruleDecl := ``rubi4122r27Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r27 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r34Nondeg, ruleDecl := ``rubi4512r34Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r34 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r44Nondeg, ruleDecl := ``rubi4512r44Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r44 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4541r17Nondeg, ruleDecl := ``rubi4541r17Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_4_1_r17 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4542r13Nondeg, ruleDecl := ``rubi4542r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_4_2_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4101r17Nondeg, ruleDecl := ``rubi4101r17Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_1_r17 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4102r6Nondeg, ruleDecl := ``rubi4102r6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_0_2_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r8Nondeg, ruleDecl := ``rubi4112r8Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r8 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r15Nondeg, ruleDecl := ``rubi4112r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4121r11Nondeg, ruleDecl := ``rubi4121r11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_1_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r62Nondeg, ruleDecl := ``rubi4122r62Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0, f ≠ 0 and b ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r62 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r24Nondeg, ruleDecl := ``rubi4512r24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r47Nondeg, ruleDecl := ``rubi4512r47Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r47 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4531r13Nondeg, ruleDecl := ``rubi4531r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_3_1_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4542r14Nondeg, ruleDecl := ``rubi4542r14Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_4_2_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Section4StatedVariants
