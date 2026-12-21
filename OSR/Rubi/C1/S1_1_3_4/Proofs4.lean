module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.Handoff.BinomialOpen
public import OSR.Handoff.BinomialPrimitive
public import OSR.Handoff.BoundsHyperbolicDeriv
public import OSR.Handoff.CalculusLogCut
public import OSR.Handoff.Final322LateAlgebra
public import OSR.Handoff.Final322Mobius
public import OSR.Handoff.FinalAlgSupport
public import OSR.Handoff.FinalInverseLocal
public import OSR.Handoff.FinalInverseSupport
public import OSR.Handoff.FinalRadicalChart
public import OSR.Handoff.FinalRadicalDouble
public import OSR.Handoff.FinalSubst
public import OSR.Handoff.HyperbolicRepairDeriv
public import OSR.Handoff.HyperbolicRepairSolve
public import OSR.Handoff.Lp37LogBoundary
public import OSR.Handoff.Lp41HyperAngles
public import OSR.Handoff.Lp41ShiftedPower
public import OSR.Handoff.Lp42OddWeight
public import OSR.Handoff.Lp42SquareSubstitution
public import OSR.Handoff.Lp45ElementaryPowers
public import OSR.Handoff.Lp45RepeatedQuadraticKernel
public import OSR.Handoff.Lp46AlgebraKernels
public import OSR.Handoff.Lp46ElementarySlopes
public import OSR.Handoff.Lp46LogChain
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp48AlgebraKernels
public import OSR.Handoff.Lp49AlgebraKernels
public import OSR.Handoff.Lp52LogKernel
public import OSR.Handoff.Lp52LogScale
public import OSR.Handoff.Lp52LogWeights
public import OSR.Handoff.Next2ArcoshDomain
public import OSR.Handoff.Next2HyperSupport
public import OSR.Handoff.Next2Rubi676Support
public import OSR.Handoff.NextInvLocal
public import OSR.Handoff.NextInvPowers
public import OSR.Handoff.NextInvSupport
public import OSR.Handoff.NextOosSupport
public import OSR.Handoff.ReauthRealDerivatives
public import OSR.Handoff.SourceComplexWitness
public import OSR.Handoff.Trig4142Primitive
public import OSR.Handoff.Trig4Support
public import OSR.Handoff.TrigComplexPrimitive
public import OSR.Handoff.TrigPowerShift
public import OSR.Handoff.TrigRecThree
public import OSR.Handoff.TrinomialSupport
public import OSR.Handoff.WeightedTrinomial
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1_3_4.Lemmas
public import OSR.Rubi.C1.S1_1_3_4.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.IntegrationRec206
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_1_3_4_Full
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.BinomialSplit
public import OSR.Toolkit.Statements.MixedTransfer
public import OSR.Toolkit.Syntax.Lp46AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp47AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp48AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp49AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp50AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp51AlgebraWitnesses
public import OSR.Toolkit.Syntax.Lp52AlgebraBounds
public import OSR.Toolkit.Syntax.NextMiscVacuous
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_4

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_4_r29 with non-degeneracy conditions (numerically checked) -/
def listRule29_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_4_r29_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "n")) (.app2 .add (.var "p") (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0)]
  priority := 12107
  description := "RUBI 1.1.3.4 #29"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#29"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_4_r29_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem binomial_rubi1134r29Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule29_nondegenerate.conditions listRule29_nondegenerate.body
      listRule29_nondegenerate.result listRule29_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule29_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨k, hk⟩, -, hM, hEd, ⟨hb, hEne⟩, -⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  have hmn : ∀ v, P.powDefined (e * v) m → P.powDefined (e * v) (m + n + 1) := fun v hv =>
    K.defined_of_eq (k + 1) hv (by rw [hn]; push_cast; ring)
  refine ⟨⟨⟨hE, hX, hA⟩, hX⟩, fun Φ h1 => ⟨⟨⟨⟨hE.mono hmn, hX, hA.mono fun v hv => K.defined_add_one hv⟩,
    hEd, Or.inl ⟨⟨hb, hEne⟩, hM⟩⟩, Or.inl ⟨hb, hM⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have he : e ≠ 0 := left_ne_zero_of_mul hEt
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb hEne) hM)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hb hM)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (hmn t hE0) ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial1 hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert (((hP1.const_mul (P.pow d 2)).mul hB).mul_const
      (P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1))).add
    (h1.const_mul (P.pow (b * (m + n * (p + 2) + 1)) (-1))) using 1
  generalize P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (b * (m + n * (p + 2) + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_eq k hEt (show m + n = m + (k : 𝕜) by rw [hn]),
    K.pow_eq (k + 1) hEt (show m + n + 1 = m + ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring),
    K.pow_add_one p hAn]
  rw [show n + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring, K.pow_int] at hi1
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  have hPX : P.pow t n = t ^ k := by rw [hn, K.pow_int]
  rw [hPX] at hY ⊢
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two, mul_zpow, zpow_add_one₀ he, zpow_add_one₀ hT] at hi1 ⊢
  generalize e ^ k = ek, t ^ k = X at *
  linear_combination (-(E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * D2)) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) +
      E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * ek * e * D1) * hi2 +
    (-(d ^ 2 * E * Z * ek * e * X * D1 * (p + 1) * b * n)) * hY

theorem listRule29_nondegenerate_fractional_real : listRule29_nondegenerate.HoldsF .real :=
  binomial_rubi1134r29Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule29_nondegenerate_fractional_complex : listRule29_nondegenerate.HoldsF .complex :=
  binomial_rubi1134r29Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Denominator condition for the order-free variant. -/
def rubi1134r29Denominator : Cond :=
  .ne (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e")
    (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.var "m")
    (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2)))) (.int 1))) (.int 0)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1

/-- RUBI 1.1.3.4 #29 without its order conditions, for integer `n`. -/
def listRule29_integerOrderFree : CRule :=
  { listRule29_nondegenerate with
    id := "integration.rubi_1_1_3_4_r29_integer_order_free"
    conditions := [.int (.var "n"), .ne (.var "e") (.int 0), rubi1134r29Denominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #29 for an integer exponent n" }

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_4_r29_integer_order_free` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem rubi1134r29IntOrderFree_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule29_integerOrderFree.conditions listRule29_integerOrderFree.body
      listRule29_integerOrderFree.result listRule29_integerOrderFree.integrals := by
  intro env hcs t hF
  simp [listRule29_integerOrderFree, listRule29_nondegenerate, rubi1134r29Denominator, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, -, hEd, ⟨hb, hEne⟩, hM⟩ := hcs
  have hn := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hE, hX, hA⟩, -⟩ := hF
  have hmn : ∀ v, P.powDefined (e * v) m → P.powDefined (e * v) (m + n + 1) := fun v hv =>
    K.defined_of_eq (k + 1) hv (by rw [hn]; push_cast; ring)
  refine ⟨⟨⟨hE, hX, hA⟩, hX⟩, fun Φ h1 => ⟨⟨⟨⟨hE.mono hmn, hX, hA.mono fun v hv => K.defined_add_one hv⟩,
    hEd, Or.inl ⟨⟨hb, hEne⟩, hM⟩⟩, Or.inl ⟨hb, hM⟩⟩, ?_⟩⟩
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hEt := K.ne_zero _ _ hE0; have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  have he : e ≠ 0 := left_ne_zero_of_mul hEt
  have hi1 := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hb hEne) hM)
  have hi2 := K.mul_pow_neg_one (mul_ne_zero hb hM)
  have hP1 := K.hasDerivAt_comp (f := fun v => e * v) (hmn t hE0) ((hasDerivAt_id' t).const_mul e)
  have hB := K.hasDerivAt_binomial1 hX0 (K.defined_add_one hA0)
  have hY := (K.pow_eq_sub_one_mul n hT).symm
  convert (((hP1.const_mul (P.pow d 2)).mul hB).mul_const
      (P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1))).add
    (h1.const_mul (P.pow (b * (m + n * (p + 2) + 1)) (-1))) using 1
  generalize P.pow (b * P.pow e (n + 1) * (m + n * (p + 2) + 1)) (-1) = D1 at hi1 ⊢
  generalize P.pow (b * (m + n * (p + 2) + 1)) (-1) = D2 at hi2 ⊢
  simp only [add_sub_cancel_right]
  rw [K.pow_eq k hEt (show m + n = m + (k : 𝕜) by rw [hn]),
    K.pow_eq (k + 1) hEt (show m + n + 1 = m + ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring),
    K.pow_add_one p hAn]
  rw [show n + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hn]; push_cast; ring, K.pow_int] at hi1
  generalize P.pow (e * t) m = E, P.pow (a + b * P.pow t n) p = Z at *
  have hPX : P.pow t n = t ^ k := by rw [hn, K.pow_int]
  rw [hPX] at hY ⊢
  generalize P.pow t (n - 1) = Y at hY ⊢
  simp only [K.pow_two, mul_zpow, zpow_add_one₀ he, zpow_add_one₀ hT] at hi1 ⊢
  generalize e ^ k = ek, t ^ k = X at *
  linear_combination (-(E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * D2)) * hi1 +
    (-(E * Z * (c + d * X) ^ 2) +
      E * Z * (d ^ 2 * X * ((m + n + 1) * (a + b * X) + b * n * (p + 1) * X)) * ek * e * D1) * hi2 +
    (-(d ^ 2 * E * Z * ek * e * X * D1 * (p + 1) * b * n)) * hY

theorem listRule29_integerOrderFree_fractional_real : listRule29_integerOrderFree.HoldsF .real :=
  rubi1134r29IntOrderFree_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule29_integerOrderFree_fractional_complex : listRule29_integerOrderFree.HoldsF .complex :=
  rubi1134r29IntOrderFree_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and the result is undefined there (Lean theorem OSR.Lp62Cx18.rubi1134r29_counterexample_complex). -/
theorem listRule29_counterexample_complex : ¬ listRule29.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule29.conditions listRule29.body listRule29.result listRule29.integrals
  have ivm12 : intValue? (-12 : ℂ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℂ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℂ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℂ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℂ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℂ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℂ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℂ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℂ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℂ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℂ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℂ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℂ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (4 : ℂ) else if s = "d" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else 0) (1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (4 : ℂ) else if s = "d" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else 0) (1 : ℂ) listRule29.body (by simp [listRule29, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [listRule29, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))))
    (fun h w => w * (((listRule29.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" then (4 : ℂ) else if s = "d" then (-1 : ℂ) else if s = "n" then (1 : ℂ) else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp [listRule29, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp only [listRule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [listRule29, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, recEnv] at h <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [S1.lp62Cx18_cx_sqrt_eq_zero, S1.lp62Cx18_cx_sqrt_one, cx_sin_one, cx_cos_one, S1.lp62Cx18_cx_sqrt_2, S1.lp62Cx18_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, S1.lp62Cx18_cx_sqrt_3, S1.lp62Cx18_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, S1.lp62Cx18_cx_sqrt_4, S1.lp62Cx18_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, S1.lp62Cx18_cx_sqrt_5, S1.lp62Cx18_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, S1.lp62Cx18_cx_sqrt_6, S1.lp62Cx18_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, S1.lp62Cx18_cx_sqrt_7, S1.lp62Cx18_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, S1.lp62Cx18_cx_sqrt_8, S1.lp62Cx18_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, S1.lp62Cx18_cx_sqrt_9, S1.lp62Cx18_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, S1.lp62Cx18_cx_sqrt_10, S1.lp62Cx18_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, S1.lp62Cx18_cx_sqrt_11, S1.lp62Cx18_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, S1.lp62Cx18_cx_sqrt_12, S1.lp62Cx18_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 4, d = -1, n = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1134r29_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule29_counterexample_real : ¬ listRule29.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule29.conditions listRule29.body listRule29.result listRule29.integrals
  have ivm12 : intValue? (-12 : ℝ) = some (-12) := (intValue?_eq _ _).2 (by norm_num)
  have ivm11 : intValue? (-11 : ℝ) = some (-11) := (intValue?_eq _ _).2 (by norm_num)
  have ivm10 : intValue? (-10 : ℝ) = some (-10) := (intValue?_eq _ _).2 (by norm_num)
  have ivm9 : intValue? (-9 : ℝ) = some (-9) := (intValue?_eq _ _).2 (by norm_num)
  have ivm8 : intValue? (-8 : ℝ) = some (-8) := (intValue?_eq _ _).2 (by norm_num)
  have ivm7 : intValue? (-7 : ℝ) = some (-7) := (intValue?_eq _ _).2 (by norm_num)
  have ivm6 : intValue? (-6 : ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
  have ivm5 : intValue? (-5 : ℝ) = some (-5) := (intValue?_eq _ _).2 (by norm_num)
  have ivm4 : intValue? (-4 : ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
  have ivm3 : intValue? (-3 : ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
  have ivm2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
  have ivm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have iv0 : intValue? (0 : ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
  have iv1 : intValue? (1 : ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
  have iv2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
  have iv3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
  have iv4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
  have iv5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq _ _).2 (by norm_num)
  have iv6 : intValue? (6 : ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)
  have iv7 : intValue? (7 : ℝ) = some (7) := (intValue?_eq _ _).2 (by norm_num)
  have iv8 : intValue? (8 : ℝ) = some (8) := (intValue?_eq _ _).2 (by norm_num)
  have iv9 : intValue? (9 : ℝ) = some (9) := (intValue?_eq _ _).2 (by norm_num)
  have iv10 : intValue? (10 : ℝ) = some (10) := (intValue?_eq _ _).2 (by norm_num)
  have iv11 : intValue? (11 : ℝ) = some (11) := (intValue?_eq _ _).2 (by norm_num)
  have iv12 : intValue? (12 : ℝ) = some (12) := (intValue?_eq _ _).2 (by norm_num)
  refine not_antiderivRecHolds_result (fun s => if s = "a" then (4 : ℝ) else if s = "d" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule29, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule29, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((listRule29.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" then (4 : ℝ) else if s = "d" then (-1 : ℝ) else if s = "n" then (1 : ℝ) else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [listRule29, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [listRule29, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [listRule29, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- The residual polynomial and differentiated boundary term recombine. -/
theorem rubi1134r29_coefficient {K : Type} [CommRing K]
    (a b c d m n p x : K) :
    d ^ 2 * x * ((m + n + 1) * (a + b * x) + b * n * (p + 1) * x) +
      (b * c ^ 2 * (m + n * (p + 2) + 1) +
        d * ((2 * b * c - a * d) * (m + n + 1) + 2 * b * c * n * (p + 1)) * x) =
      b * (m + n * (p + 2) + 1) * (c + d * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- This derived rule replaces the order condition by non-vanishing of e. -/
def listRule29_orderFree : CRule :=
  { listRule29_nondegenerate with
    id := "integration.rubi_1_1_3_4_r29_order_free"
    conditions := [.ne (.var "e") (.int 0), rubi1134r29Denominator]
    description := "Order-free generalization of RUBI 1.1.3.4 #29" }

/-- RUBI 1.1.3.4 #29 with nonzero denominator. -/
theorem rubi1134r29_holds_of_conditions (I : Interp K) (cs : List Cond)
    (he_mem : .ne (.var "e") (.int 0) ∈ cs)
    (hd_mem : rubi1134r29Denominator ∈ cs) :
    AntiderivRecHolds I "x" cs listRule29_nondegenerate.body
      listRule29_nondegenerate.result listRule29_nondegenerate.integrals := by
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) he_mem
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule29_nondegenerate, Defined, eval, hkm, Toolkit.integrationRec206_int_two] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule29_nondegenerate, Defined, eval, hkn, Toolkit.integrationRec206_int_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule29_nondegenerate, Defined, eval, hkp, Toolkit.integrationRec206_int_two] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkmn1 : I.toInt? (env "m" + env "n" + 1) = some (m + n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hd : env "b" * env "e" ^ (n + 1) *
      (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
    have h := hc rubi1134r29Denominator hd_mem
    have h' : (n + 1 < 0 → env "e" ≠ 0) ∧
        env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
      simpa [rubi1134r29Denominator, Cond.Holds, Defined, eval, hkn1] using h
    exact h'.2
  have hd2 : env "b" * (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
    intro h
    apply hd
    linear_combination env "e" ^ (n + 1) * h
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule29_nondegenerate.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [listRule29_nondegenerate, Defined, eval, hkm, hkn, hkp, Toolkit.integrationRec206_int_two] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [Defined, eval, hkm, hkn, hkp, he, Toolkit.integrationRec206_int_two]
    exact ⟨⟨hm0, hn0, hp0⟩, hn0⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [listRule29_nondegenerate, Defined, eval, recEnv, hkmn1, hkn1, hkn, hkp1,
      Toolkit.integrationRec206_int_neg_one, Toolkit.integrationRec206_int_two, hd, he, hd2]
    exact ⟨fun h => if hn : n < 0 then hn0 hn else hm0 (by omega),
      hn0, fun h => hp0 (by omega)⟩
  · simp only [listRule29_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (recEnv env (listRule29_nondegenerate.integrals.map (·.1)) Φ "x" w)
        listRule29_nondegenerate.result =
      env "d" ^ 2 * (env "e" * w) ^ (m + n + 1) *
        (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ +
        (env "b" * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ * Φ "I1" w := by
      intro w
      simp [listRule29_nondegenerate, eval, recEnv, hkmn1, hkn1, hkn, hkp1, Toolkit.integrationRec206_int_neg_one, Toolkit.integrationRec206_int_two]
    have hEF : eval I (Function.update env "x" t) listRule29_nondegenerate.body =
      (env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "c" + env "d" * t ^ n) ^ 2 := by
      simp [listRule29_nondegenerate, eval, hkm, hkn, hkp, Toolkit.integrationRec206_int_two]
    rw [hEF, show (fun w => eval I (recEnv env (listRule29_nondegenerate.integrals.map (·.1)) Φ "x" w)
      listRule29_nondegenerate.result) = fun w =>
      env "d" ^ 2 * (env "e" * w) ^ (m + n + 1) *
        (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ +
        (env "b" * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹ * Φ "I1" w from funext hE]
    have hI : HasDerivAt (Φ "I1")
      ((env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "b" * env "c" ^ 2 * (env "m" + env "n" * (env "p" + 2) + 1) +
          env "d" * ((2 * env "b" * env "c" - env "a" * env "d") * (env "m" + env "n" + 1) +
            2 * env "b" * env "c" * env "n" * (env "p" + 1)) * t ^ n)) t := by
      simpa [listRule29_nondegenerate, eval, hkm, hkn, hkp, Toolkit.integrationRec206_int_two, sub_eq_add_neg] using hΦ
    have he0 : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero he (ht.1 h))
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have heMN : env "e" * t ≠ 0 ∨ 0 ≤ m + n := by
      rcases he0 with he0 | hm0
      · exact Or.inl he0
      · rcases hx with hx | hn0
        · exact Or.inl (mul_ne_zero he hx)
        · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + n + 1 := heMN.imp_right (by omega)
    have hu1 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hkey : (n : K) * t ^ (n - 1) * t = (n : K) * t ^ n := by
      rcases em (n = 0) with hn0 | hn0
      · subst hn0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases hn' : n < 0
          · exact Or.inl (ht.2.1 hn')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.integrationRec206_zsucc _ _ h', sub_add_cancel]]
        ring
    have hscale : (env "e" * t) ^ (m + n) = (env "e" * t) ^ m * env "e" ^ n * t ^ n := by
      by_cases ht0 : t = 0
      · have hm0 : 0 ≤ m := by by_contra h; exact ht.1 (by omega) ht0
        lift m to ℕ using hm0
        have hn0 : 0 ≤ n := by by_contra h; exact ht.2.1 (by omega) ht0
        lift n to ℕ using hn0
        rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add, mul_pow]
        simp only [zpow_natCast]
        ring
      · rw [zpow_add₀ (mul_ne_zero he ht0), mul_zpow]
        simp only [mul_zpow]
        ring
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + n + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "d" ^ 2)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul_const _).add
      (hI.const_mul (env "b" * (env "m" + env "n" * (env "p" + 2) + 1))⁻¹)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec206_zsucc _ _ heMN, Toolkit.integrationRec206_zsucc _ _ hu]
    rw [hscale]
    generalize (env "e" * t) ^ m = E
    generalize (env "a" + env "b" * t ^ n) ^ p = U
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    rw [hm, hn, hp] at hd hd2 ⊢
    push_cast at hd hd2 ⊢
    have hi : (env "b" * env "e" ^ (n + 1) * ((m : K) + (n : K) * ((p : K) + 2) + 1))⁻¹ =
        (env "b" * ((m : K) + (n : K) * ((p : K) + 2) + 1))⁻¹ *
          (env "e" ^ n)⁻¹ * (env "e")⁻¹ := by
      rw [Toolkit.integrationRec206_zsucc _ _ (Or.inl he)]
      rw [← mul_inv]
      rw [← mul_inv]
      congr 1
      ring
    rw [hi]
    have hb : env "b" ≠ 0 := left_ne_zero_of_mul hd2
    have hL : (m : K) + (n : K) * ((p : K) + 2) + 1 ≠ 0 := right_ne_zero_of_mul hd2
    have hen : env "e" ^ n ≠ 0 := zpow_ne_zero _ he
    field_simp [hb, hL, he, hen]
    linear_combination
      (env "d" ^ 2 * E * U * T * env "b" * (p + 1)) * hkey

/-- The original conditions imply the order-free conditions for interpretations
    that interpret positivity of integer constants faithfully. -/
theorem rubi1134r29OriginalConditions_imply_OrderFree (I : Interp K)
    (hlt : ∀ j : ℤ, I.lt 0 (j : K) → 0 < j) (env : String → K)
    (hc : ∀ c ∈ listRule29_nondegenerate.conditions, c.Holds I env) :
    ∀ c ∈ listRule29_orderFree.conditions, c.Holds I env := by
  have hi := hc (.int (.var "n")) (by simp [listRule29_nondegenerate])
  obtain ⟨n, hn⟩ : ∃ n : ℤ, I.toInt? (env "n") = some n := by
    simpa [Cond.Holds, Defined, eval] using hi
  have hn' : env "n" = (n : K) := (I.toInt?_eq _ _).1 hn
  have hpos := hc (.gt (.var "n") (.int 0)) (by simp [listRule29_nondegenerate])
  have hnpos : 0 < n := hlt n (by simpa [Cond.Holds, Defined, eval, hn'] using hpos)
  have hd := hc rubi1134r29Denominator (by simp [listRule29_nondegenerate, rubi1134r29Denominator])
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn']; push_cast; ring)
  have hd' : env "b" * env "e" ^ (n + 1) *
      (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
    have h : (n + 1 < 0 → env "e" ≠ 0) ∧
        env "b" * env "e" ^ (n + 1) * (env "m" + env "n" * (env "p" + 2) + 1) ≠ 0 := by
      simpa [rubi1134r29Denominator, Cond.Holds, Defined, eval, hkn1] using hd
    exact h.2
  have he : env "e" ≠ 0 := by
    intro h
    apply hd'
    rw [h, zero_zpow (n + 1) (by omega)]
    ring
  intro c hmem
  simp only [listRule29_orderFree, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simpa [Cond.Holds, Defined, eval] using he
  · exact hd

theorem integrationRec206_rubi1134r29Nondeg_holds (I : Interp K)
    (hlt : ∀ j : ℤ, I.lt 0 (j : K) → 0 < j) :
    AntiderivRecHolds I "x" listRule29_nondegenerate.conditions listRule29_nondegenerate.body
      listRule29_nondegenerate.result listRule29_nondegenerate.integrals := by
  intro env hc t hF
  exact rubi1134r29_holds_of_conditions I _ (by simp [listRule29_orderFree])
    (by simp [listRule29_orderFree]) env
    (rubi1134r29OriginalConditions_imply_OrderFree I hlt env hc) t hF

theorem listRule29_orderFree_real : listRule29_orderFree.Holds .real :=
  rubi1134r29_holds_of_conditions Interp.real _ (by simp [listRule29_orderFree])
    (by simp [listRule29_orderFree])

theorem listRule29_orderFree_complex : listRule29_orderFree.Holds .complex :=
  rubi1134r29_holds_of_conditions Interp.complex _ (by simp [listRule29_orderFree])
    (by simp [listRule29_orderFree])

theorem listRule29_nondegenerate_real : listRule29_nondegenerate.Holds .real :=
  integrationRec206_rubi1134r29Nondeg_holds Interp.real (by intro j h; change (0 : ℝ) < (j : ℝ) at h; exact_mod_cast h)

theorem listRule29_nondegenerate_complex : listRule29_nondegenerate.Holds .complex :=
  integrationRec206_rubi1134r29Nondeg_holds Interp.complex (by intro j h; have h' := h.2.2; exact_mod_cast h')

end

section
open OSR OSR.Calculus OSR.IntegrationNum1

theorem listRule29_integerOrderFree_real : listRule29_integerOrderFree.Holds .real :=
  rubi1134r29_holds_of_conditions Interp.real _ (by simp [listRule29_integerOrderFree])
    (by simp [listRule29_integerOrderFree])

theorem listRule29_integerOrderFree_complex : listRule29_integerOrderFree.Holds .complex :=
  rubi1134r29_holds_of_conditions Interp.complex _ (by simp [listRule29_integerOrderFree])
    (by simp [listRule29_integerOrderFree])

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.scaled
  _root_.OSR.Toolkit.Statements.binomialBody _root_.OSR.Toolkit.Statements.binomialInts
  _root_.OSR.Rubi.S1_1_3_4.listRule29_nondegenerate _root_.OSR.Rubi.S1_1_3_4.rubi1134r29Denominator
  _root_.OSR.Rubi.S1_1_3_4.rule55
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #29 over `ℝ`: lowering the degree in `x^n`. -/
theorem rubi1134r29OrderFree_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (scale : ∀ e x m n : 𝕜, P.powDefined e n → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    AntiderivRecHoldsF I P "x" listRule29_orderFree.conditions
      listRule29_orderFree.body
      listRule29_orderFree.result
        listRule29_orderFree.integrals := by
  intro env hcs t hF
  simp [listRule29_orderFree, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨hn1, hd⟩⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hen : P.powDefined e n := by simpa using K.defined_add_neg_one hn1
  obtain ⟨⟨hb, hen1⟩, hs0⟩ := hd
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) := scale e x m n hen h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => K.defined_add_one (hs x hx.1 hx.2).2.2.1
  obtain ⟨-, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_scale hXn.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul
    (d ^ 2 * (b * P.pow e (n + 1) * (m + n * (p + 2) + 1))⁻¹)).add
    (h1.const_mul ((b * (m + n * (p + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_one (m + n) hX0, hXn1, K.pow_add_one n he0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hs' : m + n * (p + 2) + 1 = s at hs0 ⊢
  field_simp
  rw [← hzA, ← hs']
  ring

theorem listRule29_orderFree_fractional_real : listRule29_orderFree.HoldsF .real :=
  rubi1134r29OrderFree_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_scale'

/-- #29 without order conditions over `ℂ`: at `a = b = 1`, `e = i`, `n = 1/2`, all other constants
`0` and `x = i` the integrand is defined, but the result contains `(-1)^(3/2)`. -/
theorem listRule29_orderFree_fractional_counterexample_complex :
    ¬listRule29_orderFree.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then 1 else if s = "e" then
    Complex.I else if s = "n" then 1/2 else 0
  have hcs : ∀ c ∈ listRule29_orderFree.conditions,
      CondF Interp.complex PowerExt.complex env c := by
    simp [listRule29_orderFree, CondF, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex]
    exact Or.inl (by simp [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ v in 𝓝 (Complex.I : ℂ), DefinedF Interp.complex PowerExt.complex
    (Function.update env "x" v)
      listRule29_orderFree.body := by
    simp [listRule29_orderFree, DefinedF, evalF, env, PowerExt.complex,
      Interp.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 Complex.I, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff])
    have h1 : ∀ᶠ x in 𝓝 Complex.I, x ≠ 1 :=
      eventually_ne_nhds fun h => by simpa using congrArg Complex.re h
    refine ⟨⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩,
      h0.mono fun x h => Or.inl h, h1.mono fun x h => Or.inr ⟨fun h' => h ?_, 0, by simp⟩⟩,
      h0.mono fun x h => Or.inl h, 2, (intValue?_eq _ _).2 (by norm_num), by norm_num⟩
    rw [← Complex.cpow_ofNat_inv_pow x 2, eq_neg_of_add_eq_zero_right h']
    norm_num
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ listRule29_orderFree.integrals,
      HasDerivAt (Φ i.1) (evalF Interp.complex PowerExt.complex
        (Function.update env "x" Complex.I) i.2) Complex.I := by
    refine ⟨fun _ v => evalF Interp.complex PowerExt.complex (Function.update env "x" Complex.I)
      ((listRule29_orderFree.integrals.map Prod.snd).headD (.int 0)) * v, fun i
        hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs Complex.I hF).2 Φ hΦ).1.self_of_nhds
  simp [listRule29_orderFree, DefinedF, evalF, recEnv, env, PowerExt.complex,
    Interp.complex,
    Function.update] at hG
  exact hG.1.1.1.2.elim (by norm_num [Complex.mem_slitPlane_iff])
    (not_int 3 2 (by norm_num) (by norm_num))

end

end OSR.Rubi.S1_1_3_4
