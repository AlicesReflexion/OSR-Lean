module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Stated.Section2_3
public import OSR.Rubi.Stated.Section3_2_1
public import OSR.Rubi.Stated.Section6_7_7
public import OSR.Rubi.Stated.Section6_7_8
public import OSR.Rubi.Stated.Section6_7_9

@[expose] public section

/-! # Mechanically stated rules with the missing nonzero conditions

Each rule here copies a rule of `OSR/Rubi/Stated/` that is refuted over `ℝ` and appends the
conditions that it lacks. The refuted rule stays in the catalogue. -/

namespace OSR.Rubi.Section2_3_6StatedVariants

open OSR OSR.Calculus

/-- `rubi23r25` with the condition `f ≠ 0`. -/
def rubi23r25Nondeg : CRule :=
  { Rubi.Section2_3.rubi23r25 with
    id := Rubi.Section2_3.rubi23r25.id ++ "_nondegenerate"
    conditions := Rubi.Section2_3.rubi23r25.conditions ++ [.ne (.var "f") (.int 0)] }

/-- `rubi23r34` with the condition `h ≠ 0`. -/
def rubi23r34Nondeg : CRule :=
  { Rubi.Section2_3.rubi23r34 with
    id := Rubi.Section2_3.rubi23r34.id ++ "_nondegenerate"
    conditions := Rubi.Section2_3.rubi23r34.conditions ++ [.ne (.var "h") (.int 0)] }

/-- `rubi677r8` with the condition `e ≠ 0`. -/
def rubi677r8Nondeg : CRule :=
  { Rubi.Section6_7_7.rubi677r8 with
    id := Rubi.Section6_7_7.rubi677r8.id ++ "_nondegenerate"
    conditions := Rubi.Section6_7_7.rubi677r8.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi677r15` with the condition `e ≠ 0`. -/
def rubi677r15Nondeg : CRule :=
  { Rubi.Section6_7_7.rubi677r15 with
    id := Rubi.Section6_7_7.rubi677r15.id ++ "_nondegenerate"
    conditions := Rubi.Section6_7_7.rubi677r15.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi677r16` with the condition `e ≠ 0`. -/
def rubi677r16Nondeg : CRule :=
  { Rubi.Section6_7_7.rubi677r16 with
    id := Rubi.Section6_7_7.rubi677r16.id ++ "_nondegenerate"
    conditions := Rubi.Section6_7_7.rubi677r16.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi677r17` with the condition `e ≠ 0`. -/
def rubi677r17Nondeg : CRule :=
  { Rubi.Section6_7_7.rubi677r17 with
    id := Rubi.Section6_7_7.rubi677r17.id ++ "_nondegenerate"
    conditions := Rubi.Section6_7_7.rubi677r17.conditions ++ [.ne (.var "e") (.int 0)] }

/-- `rubi677r18` with the condition `e ≠ 0`. -/
def rubi677r18Nondeg : CRule :=
  { Rubi.Section6_7_7.rubi677r18 with
    id := Rubi.Section6_7_7.rubi677r18.id ++ "_nondegenerate"
    conditions := Rubi.Section6_7_7.rubi677r18.conditions ++ [.ne (.var "e") (.int 0)] }

/-- Catalogue entries of the variants. -/
def entries : List CEntry := [
  { rule := rubi23r25Nondeg, ruleDecl := ``rubi23r25Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition f ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_2_3_r25 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi23r34Nondeg, ruleDecl := ``rubi23r34Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition h ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_2_3_r34 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi677r8Nondeg, ruleDecl := ``rubi677r8Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_6_7_7_r8 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi677r15Nondeg, ruleDecl := ``rubi677r15Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_6_7_7_r15 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi677r16Nondeg, ruleDecl := ``rubi677r16Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_6_7_7_r16 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi677r17Nondeg, ruleDecl := ``rubi677r17Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_6_7_7_r17 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] },
  { rule := rubi677r18Nondeg, ruleDecl := ``rubi677r18Nondeg, proofs := [], unproved := [.real,
    .complex],
    findings := ["strengthened: the condition e ≠ 0 is appended to the converted v0.1 conditions. integration.rubi_6_7_7_r18 remains in the catalogue as refuted; it also allows the excluded values, at which its result is not an antiderivative of the integrand or is not defined. This variant is proved under the extension fractional_powers/1; it has no v1 proof yet."] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then
      e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.Rubi.Section2_3_6StatedVariants
