module

public import OSR.FractionalPower.Direct
public import OSR.FractionalPower.Linear
public import OSR.FractionalPower.Binomial
public import OSR.FractionalPower.Quadratic
public import OSR.Rubi.Section1_1_1_1
public import OSR.Rubi.Section1_2_1_3
public import OSR.Rubi.Section1_2_3_4

@[expose] public section

/-!
# Fractional powers: verification records

Each entry names an Integration rule, exactly as the v1 catalogue states it,
and the theorems of `CRule.HoldsF` that prove it under the extension
`fractional_powers/1`.  The exporter checks the rule against the v1
catalogue, the type of each theorem and its axioms, and writes these records
to their own file; the v1 records are untouched.

The extension's reading of `arith1#power` agrees with CMP 1 of `arith1`
(`x^y = exp(y ln x)`) at a positive real base and at a complex base off the
cut (`real_pow_cmp1`, `complex_pow_cmp1`), and with v1 at integer exponents
(`evalF_eq_eval`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- CMP 1 of `arith1#power` for the real extension, at a positive base. -/
theorem real_pow_cmp1 {u : ℝ} (hu : 0 < u) (p : ℝ) :
    PowerExt.real.pow u p = Real.exp (p * Real.log u) := by
  change u ^ p = _
  rw [Real.rpow_def_of_pos hu, mul_comm]

/-- CMP 1 of `arith1#power` for the complex extension, at a nonzero base
(with the principal logarithm). -/
theorem complex_pow_cmp1 {u : ℂ} (hu : u ≠ 0) (p : ℂ) :
    PowerExt.complex.pow u p = Complex.exp (p * Complex.log u) := by
  change u ^ p = _
  rw [Complex.cpow_def_of_ne_zero hu, mul_comm]

/-- A verification record of the extension. -/
structure Entry where
  rule : CRule
  ruleDecl : Lean.Name
  proofs : List (Domain × Lean.Name)
  deriving Repr, Inhabited

/-- The records of `fractional_powers/1`, in the order of the v1 catalogue's
source files. -/
def catalog : List Entry := [
  { rule := Integration.power, ruleDecl := ``Integration.power,
    proofs := [(.real, ``power_real), (.complex, ``power_complex)] },
  { rule := IntegrationRec37.linearPowerNondeg, ruleDecl := ``IntegrationRec37.linearPowerNondeg,
    proofs := [(.real, ``linearPowerNondeg_real), (.complex, ``linearPowerNondeg_complex)] },
  { rule := IntegrationRec16.linLinPow, ruleDecl := ``IntegrationRec16.linLinPow,
    proofs := [(.real, ``linLinPow_real), (.complex, ``linLinPow_complex)] },
  { rule := IntegrationRec38.rubi1132r3Nondeg, ruleDecl := ``IntegrationRec38.rubi1132r3Nondeg,
    proofs := [(.real, ``rubi1132r3Nondeg_real), (.complex, ``rubi1132r3Nondeg_complex)] },
  { rule := IntegrationRec38.rubi1132r6Nondeg, ruleDecl := ``IntegrationRec38.rubi1132r6Nondeg,
    proofs := [(.real, ``rubi1132r6Nondeg_real), (.complex, ``rubi1132r6Nondeg_complex)] },
  { rule := IntegrationRec95.powerLogLinearNondeg,
    ruleDecl := ``IntegrationRec95.powerLogLinearNondeg,
    proofs := [(.real, ``powerLogLinearNondeg_real)] },
  { rule := IntegrationNum1.rubi1113r24Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r24Nondeg,
    proofs := [(.real, ``rubi1113r24Nondeg_real), (.complex, ``rubi1113r24Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1113r25Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r25Nondeg,
    proofs := [(.real, ``rubi1113r25Nondeg_real), (.complex, ``rubi1113r25Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1113r26Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r26Nondeg,
    proofs := [(.real, ``rubi1113r26Nondeg_real), (.complex, ``rubi1113r26Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1113r27Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r27Nondeg,
    proofs := [(.real, ``rubi1113r27Nondeg_real), (.complex, ``rubi1113r27Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1113r28Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r28Nondeg,
    proofs := [(.real, ``rubi1113r28Nondeg_real), (.complex, ``rubi1113r28Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1113r30Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r30Nondeg,
    proofs := [(.real, ``rubi1113r30Nondeg_real), (.complex, ``rubi1113r30Nondeg_complex)] },
  { rule := IntegrationRec93.linTwoPowNondeg, ruleDecl := ``IntegrationRec93.linTwoPowNondeg,
    proofs := [(.real, ``linTwoPowNondeg_real), (.complex, ``linTwoPowNondeg_complex)] },
  { rule := IntegrationNum1.rubi1132r83Nondeg, ruleDecl := ``IntegrationNum1.rubi1132r83Nondeg,
    proofs := [(.real, ``rubi1132r83Nondeg_real), (.complex, ``rubi1132r83Nondeg_complex)] },
  { rule := IntegrationNum1.binomPowLinNondeg, ruleDecl := ``IntegrationNum1.binomPowLinNondeg,
    proofs := [(.real, ``binomPowLinNondeg_real), (.complex, ``binomPowLinNondeg_complex)] },
  { rule := IntegrationRec.splitBinomial, ruleDecl := ``IntegrationRec.splitBinomial,
    proofs := [(.real, ``splitBinomial_real), (.complex, ``splitBinomial_complex)] },
  { rule := IntegrationNum1.rubi1135r7Nondeg, ruleDecl := ``IntegrationNum1.rubi1135r7Nondeg,
    proofs := [(.real, ``rubi1135r7Nondeg_real), (.complex, ``rubi1135r7Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1135r8Nondeg, ruleDecl := ``IntegrationNum1.rubi1135r8Nondeg,
    proofs := [(.real, ``rubi1135r8Nondeg_real), (.complex, ``rubi1135r8Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1135r30Nondeg, ruleDecl := ``IntegrationNum1.rubi1135r30Nondeg,
    proofs := [(.real, ``rubi1135r30Nondeg_real), (.complex, ``rubi1135r30Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1135r31Nondeg, ruleDecl := ``IntegrationNum1.rubi1135r31Nondeg,
    proofs := [(.real, ``rubi1135r31Nondeg_real), (.complex, ``rubi1135r31Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1113r19Nondeg, ruleDecl := ``IntegrationNum1.rubi1113r19Nondeg,
    proofs := [(.real, ``rubi1113r19Nondeg_real), (.complex, ``rubi1113r19Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1133r15Nondeg, ruleDecl := ``IntegrationNum1.rubi1133r15Nondeg,
    proofs := [(.real, ``rubi1133r15Nondeg_real), (.complex, ``rubi1133r15Nondeg_complex)] },
  { rule := IntegrationRec93.linTrinomPowNondeg, ruleDecl := ``IntegrationRec93.linTrinomPowNondeg,
    proofs := [(.real, ``linTrinomPowNondeg_real), (.complex, ``linTrinomPowNondeg_complex)] },
  { rule := Lp45Algebra.r1128c43Nondeg, ruleDecl := ``Lp45Algebra.r1128c43Nondeg,
    proofs := [(.real, ``r1128c43Nondeg_real), (.complex, ``r1128c43Nondeg_complex)] },
  { rule := Lp45Algebra.r1128c112Nondeg, ruleDecl := ``Lp45Algebra.r1128c112Nondeg,
    proofs := [(.real, ``r1128c112Nondeg_real), (.complex, ``r1128c112Nondeg_complex)] },
  { rule := Lp42Algebra.r1124c20, ruleDecl := ``Lp42Algebra.r1124c20,
    proofs := [(.real, ``r1124c20_real), (.complex, ``r1124c20_complex)] },
  { rule := Lp42Algebra.r1122c4, ruleDecl := ``Lp42Algebra.r1122c4,
    proofs := [(.real, ``r1122c4_real), (.complex, ``r1122c4_complex)] },
  { rule := Lp42Algebra.r1222c16, ruleDecl := ``Lp42Algebra.r1222c16,
    proofs := [(.real, ``r1222c16_real), (.complex, ``r1222c16_complex)] },
  { rule := Lp47Algebra.r1111c4, ruleDecl := ``Lp47Algebra.r1111c4,
    proofs := [(.real, ``r1111c4_real), (.complex, ``r1111c4_complex)] },
  { rule := IntegrationRec10.quadPowReduce, ruleDecl := ``IntegrationRec10.quadPowReduce,
    proofs := [(.real, ``quadPowReduce_real), (.complex, ``quadPowReduce_complex)] },
  { rule := IntegrationRec114.logBinWeightedNondeg, ruleDecl := ``IntegrationRec114.logBinWeightedNondeg,
    proofs := [(.real, ``logBinWeightedNondeg_real)] },
  { rule := IntegrationNum1.rubi1212r67Nondeg, ruleDecl := ``IntegrationNum1.rubi1212r67Nondeg,
    proofs := [(.real, ``rubi1212r67Nondeg_real), (.complex, ``rubi1212r67Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1134r27Nondeg, ruleDecl := ``IntegrationNum1.rubi1134r27Nondeg,
    proofs := [(.real, ``rubi1134r27Nondeg_real), (.complex, ``rubi1134r27Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1134r28Nondeg, ruleDecl := ``IntegrationNum1.rubi1134r28Nondeg,
    proofs := [(.real, ``rubi1134r28Nondeg_real), (.complex, ``rubi1134r28Nondeg_complex)] },
  { rule := IntegrationNum1.rubi1134r29Nondeg, ruleDecl := ``IntegrationNum1.rubi1134r29Nondeg,
    proofs := [(.real, ``rubi1134r29Nondeg_real), (.complex, ``rubi1134r29Nondeg_complex)] },
  { rule := Rubi.Section1_1_3_4.rubi1134r27IntOrderFree, ruleDecl := ``Rubi.Section1_1_3_4.rubi1134r27IntOrderFree,
    proofs := [(.real, ``rubi1134r27IntOrderFree_real), (.complex, ``rubi1134r27IntOrderFree_complex)] },
  { rule := Rubi.Section1_1_3_4.rubi1134r28IntOrderFree, ruleDecl := ``Rubi.Section1_1_3_4.rubi1134r28IntOrderFree,
    proofs := [(.real, ``rubi1134r28IntOrderFree_real), (.complex, ``rubi1134r28IntOrderFree_complex)] },
  { rule := Rubi.Section1_1_3_4.rubi1134r29IntOrderFree, ruleDecl := ``Rubi.Section1_1_3_4.rubi1134r29IntOrderFree,
    proofs := [(.real, ``rubi1134r29IntOrderFree_real), (.complex, ``rubi1134r29IntOrderFree_complex)] },
  { rule := Lp47Algebra.r1111c2, ruleDecl := ``Lp47Algebra.r1111c2,
    proofs := [(.real, ``Rubi.Section1_1_1_1.r1111c2_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.r1111c2_holdsF_complex)] },
  { rule := Lp47Algebra.r1111c3, ruleDecl := ``Lp47Algebra.r1111c3,
    proofs := [(.real, ``Rubi.Section1_1_1_1.r1111c3_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.r1111c3_holdsF_complex)] },
  { rule := Lp47Algebra.r1111c5, ruleDecl := ``Lp47Algebra.r1111c5,
    proofs := [(.real, ``Rubi.Section1_1_1_1.r1111c5_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.r1111c5_holdsF_complex)] },
  { rule := Lp47Algebra.r1111c6, ruleDecl := ``Lp47Algebra.r1111c6,
    proofs := [(.real, ``Rubi.Section1_1_1_1.r1111c6_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.r1111c6_holdsF_complex)] },
  { rule := Lp49Algebra.r1111c9Nondeg, ruleDecl := ``Lp49Algebra.r1111c9Nondeg,
    proofs := [(.real, ``Rubi.Section1_1_1_1.r1111c9Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.r1111c9Nondeg_holdsF_complex)] },
  { rule := Lp39NewAlgebra.scaledPower, ruleDecl := ``Lp39NewAlgebra.scaledPower,
    proofs := [(.real, ``Rubi.Section1_1_1_1.scaledPower_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.scaledPower_holdsF_complex)] },
  { rule := Lp39AlgebraRepairs.scaledAffineNondeg, ruleDecl := ``Lp39AlgebraRepairs.scaledAffineNondeg,
    proofs := [(.real, ``Rubi.Section1_1_1_1.scaledAffineNondeg_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.scaledAffineNondeg_holdsF_complex)] },
  { rule := PolynomialEndpoints.scaledFlat, ruleDecl := ``PolynomialEndpoints.scaledFlat,
    proofs := [(.real, ``Rubi.Section1_1_1_1.scaledFlat_holdsF_real),
      (.complex, ``Rubi.Section1_1_1_1.scaledFlat_holdsF_complex)] },
  { rule := Lp44Algebra.r1213c9, ruleDecl := ``Lp44Algebra.r1213c9,
    proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c9_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.r1213c9_holdsF_complex)] },
  { rule := MixedTransfer.negativePoleTransfer, ruleDecl := ``MixedTransfer.negativePoleTransfer,
    proofs := [(.real, ``Rubi.Section1_2_1_3.negativePoleTransfer_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.negativePoleTransfer_holdsF_complex)] },
  { rule := MixedTransfer.negativeQuadraticTransfer, ruleDecl := ``MixedTransfer.negativeQuadraticTransfer,
    proofs := [(.real, ``Rubi.Section1_2_1_3.negativeQuadraticTransfer_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.negativeQuadraticTransfer_holdsF_complex)] },
  { rule := MixedTransfer.quadraticTransfer, ruleDecl := ``MixedTransfer.quadraticTransfer,
    proofs := [(.real, ``Rubi.Section1_2_1_3.quadraticTransfer_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.quadraticTransfer_holdsF_complex)] },
  { rule := ConstantFactor.twoFactors, ruleDecl := ``ConstantFactor.twoFactors,
    proofs := [(.real, ``Rubi.Section1_2_1_3.twoFactors_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.twoFactors_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1213r5Nondeg, ruleDecl := ``IntegrationNum1.rubi1213r5Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r5Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r5Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1213r7Nondeg, ruleDecl := ``IntegrationNum1.rubi1213r7Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r7Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r7Nondeg_holdsF_complex)] },
  { rule := Lp41AlgebraRepairs.r1213c28Nondeg, ruleDecl := ``Lp41AlgebraRepairs.r1213c28Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c28Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.r1213c28Nondeg_holdsF_complex)] },
  { rule := Lp51Algebra.r1213c35Nondeg, ruleDecl := ``Lp51Algebra.r1213c35Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c35Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.r1213c35Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1213r6Nondeg, ruleDecl := ``IntegrationNum1.rubi1213r6Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r6Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r6Nondeg_holdsF_complex)] },
  { rule := Lp40Algebra.r1213c8, ruleDecl := ``Lp40Algebra.r1213c8,
    proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c8_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.r1213c8_holdsF_complex)] },
  { rule := Lp50Algebra.r1213c2, ruleDecl := ``Lp50Algebra.r1213c2,
    proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c2_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.r1213c2_holdsF_complex)] },
  { rule := Lp50Algebra.r1213c66, ruleDecl := ``Lp50Algebra.r1213c66,
    proofs := [(.real, ``Rubi.Section1_2_1_3.r1213c66_holdsF_real)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r91, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r91,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r91_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r91_holdsF_complex)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r96, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r96,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r96_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r96_holdsF_complex)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r101, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r101,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r101_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r101_holdsF_complex)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r121, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r121,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r121_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r121_holdsF_complex)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r144, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r144,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r144_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r144_holdsF_complex)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r174, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r174,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r174_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r174_holdsF_complex)] },
  { rule := Rubi.Section1_2_1_3.rubi1213r177, ruleDecl := ``Rubi.Section1_2_1_3.rubi1213r177,
    proofs := [(.real, ``Rubi.Section1_2_1_3.rubi1213r177_holdsF_real),
      (.complex, ``Rubi.Section1_2_1_3.rubi1213r177_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r39Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r39Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r39Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r39Nondeg_holdsF_complex)] },
  { rule := IntegrationRec103.rubi1234r40Nondeg, ruleDecl := ``IntegrationRec103.rubi1234r40Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r40Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r40Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r37Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r37Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r37Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r37Nondeg_holdsF_complex)] },
  { rule := IntegrationRec103.rubi1234r38Nondeg, ruleDecl := ``IntegrationRec103.rubi1234r38Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r38Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r38Nondeg_holdsF_complex)] },
  { rule := IntegrationRec103.rubi1234r34Nondeg, ruleDecl := ``IntegrationRec103.rubi1234r34Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r34Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r34Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r31Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r31Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r31Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r31Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r32Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r32Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r32Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r32Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r35Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r35Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r35Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r35Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r36Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r36Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r36Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r36Nondeg_holdsF_complex)] },
  { rule := IntegrationRec105.rubi1234r61Nondeg, ruleDecl := ``IntegrationRec105.rubi1234r61Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r61Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r61Nondeg_holdsF_complex)] },
  { rule := IntegrationRec105.rubi1234r64Nondeg, ruleDecl := ``IntegrationRec105.rubi1234r64Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r64Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r64Nondeg_holdsF_complex)] },
  { rule := IntegrationNum1.rubi1234r18Nondeg, ruleDecl := ``IntegrationNum1.rubi1234r18Nondeg,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r18Nondeg_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r18Nondeg_holdsF_complex)] },
  { rule := IntegrationRec118.rubi1234r92, ruleDecl := ``IntegrationRec118.rubi1234r92,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r92_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r92_holdsF_complex)] },
  { rule := IntegrationRec118.rubi1234r93, ruleDecl := ``IntegrationRec118.rubi1234r93,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r93_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r93_holdsF_complex)] },
  { rule := IntegrationRec118.rubi1234r100, ruleDecl := ``IntegrationRec118.rubi1234r100,
    proofs := [(.real, ``Rubi.Section1_2_3_4.rubi1234r100_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.rubi1234r100_holdsF_complex)] },
  { rule := Lp41Algebra.r1234c75, ruleDecl := ``Lp41Algebra.r1234c75,
    proofs := [(.real, ``Rubi.Section1_2_3_4.r1234c75_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.r1234c75_holdsF_complex)] },
  { rule := Lp41Algebra.r1234c76, ruleDecl := ``Lp41Algebra.r1234c76,
    proofs := [(.real, ``Rubi.Section1_2_3_4.r1234c76_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.r1234c76_holdsF_complex)] },
  { rule := Lp50Algebra.r1234c115, ruleDecl := ``Lp50Algebra.r1234c115,
    proofs := [(.real, ``Rubi.Section1_2_3_4.r1234c115_holdsF_real),
      (.complex, ``Rubi.Section1_2_3_4.r1234c115_holdsF_complex)] }]

end OSR.FractionalPower
