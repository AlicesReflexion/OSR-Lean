module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section1_1_1_2
public import OSR.Rubi.Stated.Section1_1_1_3
public import OSR.Rubi.Stated.Section1_1_1_4
public import OSR.Rubi.Stated.Section1_1_1_7
public import OSR.Rubi.Stated.Section1_1_2_2
public import OSR.Rubi.Stated.Section1_1_2_3
public import OSR.Rubi.Stated.Section1_1_2_4

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section1StatedVariantsA

open OSR OSR.Calculus

/-- `r1113c2` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1113c2Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c2 with
    id := Rubi.Section1_1_1_3.r1113c2.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c2.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1113c9` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1113c9Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c9 with
    id := Rubi.Section1_1_1_3.r1113c9.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c9.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1113c14` with the conditions `b ≠ 0` and `d ≠ 0`. -/
def r1113c14Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c14 with
    id := Rubi.Section1_1_1_3.r1113c14.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c14.conditions ++ [.ne (.var "b") (.int 0), .ne (.var
      "d") (.int 0)] }

/-- `r1113c30` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1113c30Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c30 with
    id := Rubi.Section1_1_1_3.r1113c30.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c30.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1113c33` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def r1113c33Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c33 with
    id := Rubi.Section1_1_1_3.r1113c33.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c33.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `r1113c61` with the condition `f ≠ 0`. -/
def r1113c61Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c61 with
    id := Rubi.Section1_1_1_3.r1113c61.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c61.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi1113r29` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi1113r29Nondeg : CRule :=
  { Rubi.Section1_1_1_3.rubi1113r29 with
    id := Rubi.Section1_1_1_3.rubi1113r29.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.rubi1113r29.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `r1114c4` with the conditions `b ≠ 0`, `b c - a d ≠ 0`, `m + 1 ≠ 0` and `m + 2 ≠ 0`. -/
def r1114c4Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c4 with
    id := Rubi.Section1_1_1_4.r1114c4.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c4.conditions ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "d")))) (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.var "m")
      (.int 2)) (.int 0)] }

/-- `r1114c6` with the conditions `b ≠ 0` and `d ≠ 0`. -/
def r1114c6Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c6 with
    id := Rubi.Section1_1_1_4.r1114c6.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c6.conditions ++ [.ne (.var "b") (.int 0), .ne (.var
      "d") (.int 0)] }

/-- `r1114c9` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def r1114c9Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c9 with
    id := Rubi.Section1_1_1_4.r1114c9.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c9.conditions ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "f")))) (.int 0)] }

/-- `r1114c11` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def r1114c11Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c11 with
    id := Rubi.Section1_1_1_4.r1114c11.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c11.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `r1114c13` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1114c13Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c13 with
    id := Rubi.Section1_1_1_4.r1114c13.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c13.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1114c33` with the conditions `m + 1 ≠ 0`, `b c - a d ≠ 0`, `b e - a f ≠ 0` and `b g - a h ≠
0`. -/
def r1114c33Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c33 with
    id := Rubi.Section1_1_1_4.r1114c33.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c33.conditions ++ [.ne (.app2 .add (.var "m") (.int 1))
      (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2
      .mul (.var "a") (.var "d")))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

/-- `rubi1114r9` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def rubi1114r9Nondeg : CRule :=
  { Rubi.Section1_1_1_4.rubi1114r9 with
    id := Rubi.Section1_1_1_4.rubi1114r9.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.rubi1114r9.conditions ++ [.ne (.var "b") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `rubi1114r13` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi1114r13Nondeg : CRule :=
  { Rubi.Section1_1_1_4.rubi1114r13 with
    id := Rubi.Section1_1_1_4.rubi1114r13.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.rubi1114r13.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi1114r32` with the conditions `m + 1 ≠ 0`, `b c - a d ≠ 0`, `b e - a f ≠ 0` and `b g - a h
≠ 0`. -/
def rubi1114r32Nondeg : CRule :=
  { Rubi.Section1_1_1_4.rubi1114r32 with
    id := Rubi.Section1_1_1_4.rubi1114r32.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.rubi1114r32.conditions ++ [.ne (.app2 .add (.var "m") (.int
      1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1))
      (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var
      "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

/-- `rubi1122r8` with the condition `a ≠ 0`. -/
def rubi1122r8Nondeg : CRule :=
  { Rubi.Section1_1_2_2.rubi1122r8 with
    id := Rubi.Section1_1_2_2.rubi1122r8.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_2.rubi1122r8.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1123r33` with the condition `a ≠ 0`. -/
def rubi1123r33Nondeg : CRule :=
  { Rubi.Section1_1_2_3.rubi1123r33 with
    id := Rubi.Section1_1_2_3.rubi1123r33.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_3.rubi1123r33.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1124r28` with the condition `a ≠ 0`. -/
def rubi1124r28Nondeg : CRule :=
  { Rubi.Section1_1_2_4.rubi1124r28 with
    id := Rubi.Section1_1_2_4.rubi1124r28.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_4.rubi1124r28.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1124r43` with the condition `a ≠ 0`. -/
def rubi1124r43Nondeg : CRule :=
  { Rubi.Section1_1_2_4.rubi1124r43 with
    id := Rubi.Section1_1_2_4.rubi1124r43.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_4.rubi1124r43.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `r1113c6` with the conditions `f ≠ 0` and `c f - d e ≠ 0`. -/
def r1113c6Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c6 with
    id := Rubi.Section1_1_1_3.r1113c6.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c6.conditions ++ [.ne (.var "f") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var
      "e")))) (.int 0)] }

/-- `r1113c15` with the conditions `b e - a f ≠ 0` and `d e - c f ≠ 0`. -/
def r1113c15Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c15 with
    id := Rubi.Section1_1_1_3.r1113c15.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c15.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "c") (.var "f")))) (.int 0)] }

/-- `r1113c20` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1113c20Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c20 with
    id := Rubi.Section1_1_1_3.r1113c20.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c20.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1113c28` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def r1113c28Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c28 with
    id := Rubi.Section1_1_1_3.r1113c28.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c28.conditions ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "f")))) (.int 0)] }

/-- `r1113c32` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1113c32Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c32 with
    id := Rubi.Section1_1_1_3.r1113c32.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c32.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1113c34` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def r1113c34Nondeg : CRule :=
  { Rubi.Section1_1_1_3.r1113c34 with
    id := Rubi.Section1_1_1_3.r1113c34.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.r1113c34.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `rubi1113r6` with the conditions `f ≠ 0` and `c f - d e ≠ 0`. -/
def rubi1113r6Nondeg : CRule :=
  { Rubi.Section1_1_1_3.rubi1113r6 with
    id := Rubi.Section1_1_1_3.rubi1113r6.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.rubi1113r6.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "d") (.var "e")))) (.int 0)] }

/-- `rubi1113r31` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi1113r31Nondeg : CRule :=
  { Rubi.Section1_1_1_3.rubi1113r31 with
    id := Rubi.Section1_1_1_3.rubi1113r31.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_3.rubi1113r31.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `r1114c10` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def r1114c10Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c10 with
    id := Rubi.Section1_1_1_4.r1114c10.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c10.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `r1114c12` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def r1114c12Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c12 with
    id := Rubi.Section1_1_1_4.r1114c12.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c12.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

/-- `r1114c17` with the condition `b ≠ 0`. -/
def r1114c17Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c17 with
    id := Rubi.Section1_1_1_4.r1114c17.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c17.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `r1114c27` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m - 1 ≠ 0`. -/
def r1114c27Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c27 with
    id := Rubi.Section1_1_1_4.r1114c27.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c27.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m"))
      (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

/-- `r1114c40` with the condition `b c - a d ≠ 0`. -/
def r1114c40Nondeg : CRule :=
  { Rubi.Section1_1_1_4.r1114c40 with
    id := Rubi.Section1_1_1_4.r1114c40.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.r1114c40.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

/-- `rubi1114r11` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi1114r11Nondeg : CRule :=
  { Rubi.Section1_1_1_4.rubi1114r11 with
    id := Rubi.Section1_1_1_4.rubi1114r11.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.rubi1114r11.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

/-- `rubi1114r27` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m - 1 ≠ 0`. -/
def rubi1114r27Nondeg : CRule :=
  { Rubi.Section1_1_1_4.rubi1114r27 with
    id := Rubi.Section1_1_1_4.rubi1114r27.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_4.rubi1114r27.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

/-- `r1117c6` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m + 1 ≠ 0`. -/
def r1117c6Nondeg : CRule :=
  { Rubi.Section1_1_1_7.r1117c6 with
    id := Rubi.Section1_1_1_7.r1117c6.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_7.r1117c6.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m"))
      (.int 1)) (.int 0)] }

/-- `rubi1117r11` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m + 3 ≠ 0`. -/
def rubi1117r11Nondeg : CRule :=
  { Rubi.Section1_1_1_7.rubi1117r11 with
    id := Rubi.Section1_1_1_7.rubi1117r11.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_1_7.rubi1117r11.conditions ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.int 3)) (.int 0)] }

/-- `rubi1122r7` with the condition `a ≠ 0`. -/
def rubi1122r7Nondeg : CRule :=
  { Rubi.Section1_1_2_2.rubi1122r7 with
    id := Rubi.Section1_1_2_2.rubi1122r7.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_2.rubi1122r7.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1122r36` with the condition `a ≠ 0`. -/
def rubi1122r36Nondeg : CRule :=
  { Rubi.Section1_1_2_2.rubi1122r36 with
    id := Rubi.Section1_1_2_2.rubi1122r36.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_2.rubi1122r36.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1123r24` with the condition `a ≠ 0`. -/
def rubi1123r24Nondeg : CRule :=
  { Rubi.Section1_1_2_3.rubi1123r24 with
    id := Rubi.Section1_1_2_3.rubi1123r24.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_3.rubi1123r24.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1123r30` with the condition `a ≠ 0`. -/
def rubi1123r30Nondeg : CRule :=
  { Rubi.Section1_1_2_3.rubi1123r30 with
    id := Rubi.Section1_1_2_3.rubi1123r30.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_3.rubi1123r30.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1124r42` with the condition `a ≠ 0`. -/
def rubi1124r42Nondeg : CRule :=
  { Rubi.Section1_1_2_4.rubi1124r42 with
    id := Rubi.Section1_1_2_4.rubi1124r42.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_4.rubi1124r42.conditions ++ [.ne (.var "a") (.int 0)] }

/-- `rubi1124r49` with the condition `a ≠ 0`. -/
def rubi1124r49Nondeg : CRule :=
  { Rubi.Section1_1_2_4.rubi1124r49 with
    id := Rubi.Section1_1_2_4.rubi1124r49.id ++ "_nondegenerate"
    conditions := Rubi.Section1_1_2_4.rubi1124r49.conditions ++ [.ne (.var "a") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := r1113c2Nondeg, ruleDecl := ``r1113c2Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r2 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c9Nondeg, ruleDecl := ``r1113c9Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r9 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c14Nondeg, ruleDecl := ``r1113c14Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and d ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c30Nondeg, ruleDecl := ``r1113c30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c33Nondeg, ruleDecl := ``r1113c33Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b c - a d ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r33 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c61Nondeg, ruleDecl := ``r1113c61Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r61 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1113r29Nondeg, ruleDecl := ``rubi1113r29Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_3_r29 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c4Nondeg, ruleDecl := ``r1114c4Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0, b c - a d ≠ 0, m + 1 ≠ 0 and m + 2 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r4 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c6Nondeg, ruleDecl := ``r1114c6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and d ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c9Nondeg, ruleDecl := ``r1114c9Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r9 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c11Nondeg, ruleDecl := ``r1114c11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b c - a d ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c13Nondeg, ruleDecl := ``r1114c13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c33Nondeg, ruleDecl := ``r1114c33Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions m + 1 ≠ 0, b c - a d ≠ 0, b e - a f ≠ 0 and b g - a h ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r33 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1114r9Nondeg, ruleDecl := ``rubi1114r9Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_4_r9 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1114r13Nondeg, ruleDecl := ``rubi1114r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_4_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1114r32Nondeg, ruleDecl := ``rubi1114r32Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions m + 1 ≠ 0, b c - a d ≠ 0, b e - a f ≠ 0 and b g - a h ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_4_r32 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1122r8Nondeg, ruleDecl := ``rubi1122r8Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_2_r8 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1123r33Nondeg, ruleDecl := ``rubi1123r33Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_3_r33 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1124r28Nondeg, ruleDecl := ``rubi1124r28Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_4_r28 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1124r43Nondeg, ruleDecl := ``rubi1124r43Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_4_r43 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c6Nondeg, ruleDecl := ``r1113c6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and c f - d e ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c15Nondeg, ruleDecl := ``r1113c15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b e - a f ≠ 0 and d e - c f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c20Nondeg, ruleDecl := ``r1113c20Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r20 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c28Nondeg, ruleDecl := ``r1113c28Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r28 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c32Nondeg, ruleDecl := ``r1113c32Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r32 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1113c34Nondeg, ruleDecl := ``r1113c34Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b c - a d ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_3_r34 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1113r6Nondeg, ruleDecl := ``rubi1113r6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and c f - d e ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_3_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1113r31Nondeg, ruleDecl := ``rubi1113r31Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b c - a d ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_3_r31 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c10Nondeg, ruleDecl := ``r1114c10Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b c - a d ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r10 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c12Nondeg, ruleDecl := ``r1114c12Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r12 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c17Nondeg, ruleDecl := ``r1114c17Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r17 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c27Nondeg, ruleDecl := ``r1114c27Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0, f ≠ 0, h ≠ 0 and 2 m - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r27 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1114c40Nondeg, ruleDecl := ``r1114c40Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b c - a d ≠ 0 is appended to the converted v0.1 conditions. integration.release4173_1_1_1_4_r40 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1114r11Nondeg, ruleDecl := ``rubi1114r11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions b c - a d ≠ 0 and b e - a f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_4_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1114r27Nondeg, ruleDecl := ``rubi1114r27Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0, f ≠ 0, h ≠ 0 and 2 m - 1 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_4_r27 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r1117c6Nondeg, ruleDecl := ``r1117c6Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0, f ≠ 0, h ≠ 0 and 2 m + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_1_1_1_7_r6 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1117r11Nondeg, ruleDecl := ``rubi1117r11Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions d ≠ 0, f ≠ 0, h ≠ 0 and 2 m + 3 ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_1_1_1_7_r11 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1122r7Nondeg, ruleDecl := ``rubi1122r7Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_2_r7 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1122r36Nondeg, ruleDecl := ``rubi1122r36Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_2_r36 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1123r24Nondeg, ruleDecl := ``rubi1123r24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_3_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1123r30Nondeg, ruleDecl := ``rubi1123r30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_3_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1124r42Nondeg, ruleDecl := ``rubi1124r42Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_4_r42 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi1124r49Nondeg, ruleDecl := ``rubi1124r49Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition a ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_1_1_2_4_r49 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Section1StatedVariantsA
