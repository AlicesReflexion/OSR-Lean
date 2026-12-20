module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section4_1_1_2
public import OSR.Rubi.Stated.Section4_1_2_1
public import OSR.Rubi.Stated.Section4_1_2_2
public import OSR.Rubi.Stated.Section4_1_5
public import OSR.Rubi.Stated.Section4_3_1_2
public import OSR.Rubi.Stated.Section4_5_1_1
public import OSR.Rubi.Stated.Section4_5_1_2
public import OSR.Rubi.Stated.Section4_5_1_4
public import OSR.Rubi.Stated.Section4_5_3_1

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section3_4StatedVariantsG

open OSR OSR.Calculus

/-- `rubi4112r14` with the condition `f ≠ 0`. -/
def rubi4112r14Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r14 with
    id := Rubi.Section4_1_1_2.rubi4112r14.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r14.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4112r28` with the condition `f ≠ 0`. -/
def rubi4112r28Nondeg : CRule :=
  { Rubi.Section4_1_1_2.rubi4112r28 with
    id := Rubi.Section4_1_1_2.rubi4112r28.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_1_2.rubi4112r28.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4121r63` with the condition `f ≠ 0`. -/
def rubi4121r63Nondeg : CRule :=
  { Rubi.Section4_1_2_1.rubi4121r63 with
    id := Rubi.Section4_1_2_1.rubi4121r63.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_1.rubi4121r63.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4122r18` with the condition `f ≠ 0`. -/
def rubi4122r18Nondeg : CRule :=
  { Rubi.Section4_1_2_2.rubi4122r18 with
    id := Rubi.Section4_1_2_2.rubi4122r18.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_2_2.rubi4122r18.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi415r3` with the condition `d ≠ 0`. -/
def rubi415r3Nondeg : CRule :=
  { Rubi.Section4_1_5.rubi415r3 with
    id := Rubi.Section4_1_5.rubi415r3.id ++ "_nondegenerate"
    conditions := Rubi.Section4_1_5.rubi415r3.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `r4312c29` with the conditions `f ≠ 0` and `m + 1 ≠ 0`. -/
def r4312c29Nondeg : CRule :=
  { Rubi.Section4_3_1_2.r4312c29 with
    id := Rubi.Section4_3_1_2.r4312c29.id ++ "_nondegenerate"
    conditions := Rubi.Section4_3_1_2.r4312c29.conditions ++ [.ne (.var "f") (.int 0), .ne (.app2
      .add (.var "m") (.int 1)) (.int 0)] }

/-- `rubi4511r3` with the condition `d ≠ 0`. -/
def rubi4511r3Nondeg : CRule :=
  { Rubi.Section4_5_1_1.rubi4511r3 with
    id := Rubi.Section4_5_1_1.rubi4511r3.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_1.rubi4511r3.conditions ++ [.ne (.var "d") (.int 0)] }

/-- `rubi4512r30` with the condition `f ≠ 0`. -/
def rubi4512r30Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r30 with
    id := Rubi.Section4_5_1_2.rubi4512r30.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r30.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r57` with the condition `f ≠ 0`. -/
def rubi4512r57Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r57 with
    id := Rubi.Section4_5_1_2.rubi4512r57.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r57.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r58` with the condition `f ≠ 0`. -/
def rubi4512r58Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r58 with
    id := Rubi.Section4_5_1_2.rubi4512r58.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r58.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi4512r60` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi4512r60Nondeg : CRule :=
  { Rubi.Section4_5_1_2.rubi4512r60 with
    id := Rubi.Section4_5_1_2.rubi4512r60.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_2.rubi4512r60.conditions ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

/-- `rubi4514r13` with the condition `b ≠ 0`. -/
def rubi4514r13Nondeg : CRule :=
  { Rubi.Section4_5_1_4.rubi4514r13 with
    id := Rubi.Section4_5_1_4.rubi4514r13.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_1_4.rubi4514r13.conditions ++ [.ne (.var "b") (.int 0)] }

/-- `rubi4531r24` with the condition `f ≠ 0`. -/
def rubi4531r24Nondeg : CRule :=
  { Rubi.Section4_5_3_1.rubi4531r24 with
    id := Rubi.Section4_5_3_1.rubi4531r24.id ++ "_nondegenerate"
    conditions := Rubi.Section4_5_3_1.rubi4531r24.conditions ++ [.ne (.var "f") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi4112r14Nondeg, ruleDecl := ``rubi4112r14Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r14 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4112r28Nondeg, ruleDecl := ``rubi4112r28Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_1_2_r28 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4121r63Nondeg, ruleDecl := ``rubi4121r63Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_1_r63 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4122r18Nondeg, ruleDecl := ``rubi4122r18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_2_2_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi415r3Nondeg, ruleDecl := ``rubi415r3Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_1_5_r3 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := r4312c29Nondeg, ruleDecl := ``r4312c29Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions f ≠ 0 and m + 1 ≠ 0 are appended to the converted v0.1 conditions. integration.release4173_4_3_1_2_r29 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4511r3Nondeg, ruleDecl := ``rubi4511r3Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition d ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_1_r3 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r30Nondeg, ruleDecl := ``rubi4512r30Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r30 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r57Nondeg, ruleDecl := ``rubi4512r57Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r57 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r58Nondeg, ruleDecl := ``rubi4512r58Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r58 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4512r60Nondeg, ruleDecl := ``rubi4512r60Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the conditions a ≠ 0 and f ≠ 0 are appended to the converted v0.1 conditions. integration.rubi_4_5_1_2_r60 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4514r13Nondeg, ruleDecl := ``rubi4514r13Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition b ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_1_4_r13 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi4531r24Nondeg, ruleDecl := ``rubi4531r24Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_4_5_3_1_r24 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Section3_4StatedVariantsG
