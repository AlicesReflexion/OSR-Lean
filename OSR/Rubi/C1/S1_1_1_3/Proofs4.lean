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
public import OSR.Decide
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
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
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_3.Stated
public import OSR.Rubi.C6.S6_7_8.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.AffineTransfer
public import OSR.Toolkit.IntegrationRec
public import OSR.Toolkit.IntegrationRec13
public import OSR.Toolkit.IntegrationRec201
public import OSR.Toolkit.IntegrationRec3
public import OSR.Toolkit.IntegrationRec41
public import OSR.Toolkit.IntegrationRec45
public import OSR.Toolkit.IntegrationRec5
public import OSR.Toolkit.IntegrationRec58
public import OSR.Toolkit.IntegrationRec93
public import OSR.Toolkit.LocalSimp.ComplexSourcesA
public import OSR.Toolkit.Lp61Cx1
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Section1_1_1_3
public import OSR.Toolkit.Statements.AffineTransfer
public import OSR.Toolkit.Statements.IntegrationRec
public import OSR.Toolkit.Statements.LinearParts
public import OSR.Toolkit.Statements.LinearSplit
public import OSR.Toolkit.Statements.LinearTransfer
public import OSR.Toolkit.Statements.NumeratorReduction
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

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_3

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b x) (c + d x)^n (e + f x)^p, when d f (n + p + 2) ≠ 0 -/
def listRule8_linearTimesTwoPowersNondegenerate : CRule where
  id := "integration.linear_times_two_powers_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)]
  priority := 9111
  description := "∫ (a + b x) (c + d x)^n (e + f x)^p, when d f (n + p + 2) ≠ 0"
  provenance := S1.Helpers.integrationRec93_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#8"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.linear_times_two_powers_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem linear_linTwoPowNondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule8_linearTimesTwoPowersNondegenerate.conditions listRule8_linearTimesTwoPowersNondegenerate.body
      listRule8_linearTimesTwoPowersNondegenerate.result listRule8_linearTimesTwoPowersNondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule8_linearTimesTwoPowersNondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨hC, hE⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hs)
  convert ((((K.hasDerivAt_affine1 (K.defined_add_one hC0)).const_mul b).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 2)) (-1))).add
    (hΦ.const_mul ((a * d * f * (n + p + 2) + -(b * (d * e * (n + 1) + c * f * (p + 1)))) *
      P.pow (d * f * (n + p + 2)) (-1))) using 1
  generalize P.pow (d * f * (n + p + 2)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  generalize P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  linear_combination (-((a + b * t) * Y * Z)) * hi

theorem listRule8_linearTimesTwoPowersNondegenerate_fractional_real : listRule8_linearTimesTwoPowersNondegenerate.HoldsF .real :=
  linear_linTwoPowNondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule8_linearTimesTwoPowersNondegenerate_fractional_complex : listRule8_linearTimesTwoPowersNondegenerate.HoldsF .complex :=
  linear_linTwoPowNondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_1_3_r19 with non-degeneracy conditions (numerically checked) -/
def listRule19_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r19_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2))))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)]
  priority := 12104
  description := "RUBI 1.1.1.3 #19"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#19"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_1_3_r19_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem linear_rubi1113r19Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" listRule19_nondegenerate.conditions listRule19_nondegenerate.body
      listRule19_nondegenerate.result listRule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule19_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hN⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  refine ⟨⟨hC, hE⟩, fun Φ h1 => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
    hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hN⟩⟩, ?_⟩⟩
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hN)
  have hL : HasDerivAt (fun v => b * (a + b * v)) (b * b) t := by
    simpa using (((hasDerivAt_id' t).const_mul b).const_add a).const_mul b
  convert ((((hL.mul (K.hasDerivAt_affine1 (K.defined_add_one hC0))).mul
    (K.hasDerivAt_affine1 (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 3)) (-1))).add
    (h1.const_mul (P.pow (d * f * (n + p + 3)) (-1)))) using 1
  generalize P.pow (d * f * (n + p + 3)) (-1) = D at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  simp only [K.pow_two]
  generalize P.pow (c + d * t) n = X, P.pow (e + f * t) p = Y
  linear_combination (-(X * Y * (a + b * t) ^ 2)) * hi

theorem listRule19_nondegenerate_fractional_real : listRule19_nondegenerate.HoldsF .real :=
  linear_rubi1113r19Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule19_nondegenerate_fractional_complex : listRule19_nondegenerate.HoldsF .complex :=
  linear_rubi1113r19Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem linearTransfer_holds (C : Calc I) : listRule8_linearTimesTwoPowersTransfer.HoldsIn I := by
  show AntiderivRecHolds I "x" listRule8_linearTimesTwoPowersTransfer.conditions listRule8_linearTimesTwoPowersTransfer.body
    listRule8_linearTimesTwoPowersTransfer.result listRule8_linearTimesTwoPowersTransfer.integrals
  refine antiderivRec_lin2 C _ (Toolkit.Statements.pairOfPowers (.var "n")) (Toolkit.Statements.pairOfPowers (Toolkit.Statements.increment "n"))
    (Toolkit.Statements.offset "c" "d" "a" "b") (Toolkit.Statements.ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [listRule8_linearTimesTwoPowersTransfer])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [listRule8_linearTimesTwoPowersTransfer, Toolkit.Statements.linearParts_affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule8_linearTimesTwoPowersTransfer, Toolkit.Statements.linearParts_affine, Defined, eval, hp] at h0
  norm_num [listRule8_linearTimesTwoPowersTransfer, Toolkit.Statements.linearParts_affine, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule8_linearTimesTwoPowersTransfer, Toolkit.Statements.pairOfPowers, Toolkit.Statements.linearParts_affine, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hn, hp, Toolkit.affineTransfer_readNext hn, Toolkit.affineTransfer_readInv, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ n h0.1, Toolkit.exchange (env "c") _ (env "a") (env "b") t hd]
  ring

theorem listRule8_linearTimesTwoPowersTransfer_real : listRule8_linearTimesTwoPowersTransfer.Holds .real :=
  linearTransfer_holds Calc.real

theorem listRule8_linearTimesTwoPowersTransfer_complex : listRule8_linearTimesTwoPowersTransfer.Holds .complex :=
  linearTransfer_holds Calc.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.complexSourcesA_intAtP9 _root_.OSR.Toolkit.complexSourcesA_intAtP8 _root_.OSR.Toolkit.complexSourcesA_intAtP7 _root_.OSR.Toolkit.complexSourcesA_intAtP6 _root_.OSR.Toolkit.complexSourcesA_intAtP5 _root_.OSR.Toolkit.complexSourcesA_intAtP4 _root_.OSR.Toolkit.complexSourcesA_intAtP3 _root_.OSR.Toolkit.complexSourcesA_intAtP2 _root_.OSR.Toolkit.complexSourcesA_intAtP14 _root_.OSR.Toolkit.complexSourcesA_intAtP13 _root_.OSR.Toolkit.complexSourcesA_intAtP12 _root_.OSR.Toolkit.complexSourcesA_intAtP11 _root_.OSR.Toolkit.complexSourcesA_intAtP10 _root_.OSR.Toolkit.complexSourcesA_intAtP1 _root_.OSR.Toolkit.complexSourcesA_intAtP0 _root_.OSR.Toolkit.complexSourcesA_intAtN9 _root_.OSR.Toolkit.complexSourcesA_intAtN8 _root_.OSR.Toolkit.complexSourcesA_intAtN7 _root_.OSR.Toolkit.complexSourcesA_intAtN6 _root_.OSR.Toolkit.complexSourcesA_intAtN5 _root_.OSR.Toolkit.complexSourcesA_intAtN4 _root_.OSR.Toolkit.complexSourcesA_intAtN3 _root_.OSR.Toolkit.complexSourcesA_intAtN2 _root_.OSR.Toolkit.complexSourcesA_intAtN14 _root_.OSR.Toolkit.complexSourcesA_intAtN13 _root_.OSR.Toolkit.complexSourcesA_intAtN12 _root_.OSR.Toolkit.complexSourcesA_intAtN11 _root_.OSR.Toolkit.complexSourcesA_intAtN10 _root_.OSR.Toolkit.complexSourcesA_intAtN1 _root_.OSR.Toolkit.complexSourcesA_add_sinh_one_ne _root_.OSR.Toolkit.complexSourcesA_add_sin_one_ne _root_.OSR.Toolkit.complexSourcesA_add_cosh_one_ne _root_.OSR.Toolkit.complexSourcesA_add_cos_one_ne
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.S6_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

noncomputable def env_rubi_1_1_1_3_r19 : String → ℂ := (fun _ => 0)

/-- complex: counterexample at x=1 with env = (fun s => 0). The source conditions hold and the integrand is defined near x=1. The recursive result is undefined (Lean theorem OSR.SourceComplex.rubi_1_1_1_3_r19_refuted_complex). -/
theorem listRule19_counterexample_complex : ¬ listRule19.Holds .complex := by
  apply SourceComplex.badRec listRule19 rfl env_rubi_1_1_1_3_r19 (1)
  · intro i hi
    simp only [listRule19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · cnorm listRule19 env_rubi_1_1_1_3_r19
  · source_complex_near listRule19 env_rubi_1_1_1_3_r19
  · intro Φ
    cnorm listRule19 env_rubi_1_1_1_3_r19

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 1000000 in
/-- complex: counterexample with the parameters and point of the real counterexample, read over ℂ: the conditions hold, the integrand is defined near the point, and a residual integrand is undefined there (Lean theorem OSR.Lp61Cx1.rubi1113r20_counterexample_complex). -/
theorem listRule20_counterexample_complex : ¬ listRule20.Holds .complex := by
  show ¬ AntiderivSubstHolds Interp.complex "x" listRule20.conditions listRule20.body listRule20.result listRule20.integrals listRule20.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (-3 : ℂ) else if s = "e" then (4 : ℂ) else 0) (-1 : ℂ) ?_ (eventually_defined Calc.complex "x" (fun s => if s = "a" then (1 : ℂ) else if s = "d" then (-3 : ℂ) else if s = "e" then (4 : ℂ) else 0) (-1 : ℂ) listRule20.body (by simp [listRule20, Ok, Calc.complex, Defined, eval, Expr.varList, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, Complex.mem_slitPlane_iff] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))) (by simp [listRule20, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done)))) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule20, Cond.Holds, Defined, eval, Interp.complex, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))
  · simp [listRule20, Defined, eval, Interp.complex, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero] <;> (try first | (norm_num; done) | (norm_num [Complex.ext_iff]; done) | (simp [Complex.ext_iff]; done) | (norm_num [Complex.ext_iff, Complex.mem_slitPlane_iff]; done) | (constructor <;> norm_num [Complex.ext_iff]) | (refine ⟨?_, ?_⟩ <;> norm_num [Complex.ext_iff]) | grind | (simp only [Toolkit.lp61Cx1_cx_sqrt_eq_zero, Toolkit.lp61Cx1_cx_sqrt_one, cx_sin_one, cx_cos_one, Toolkit.lp61Cx1_cx_sqrt_2, Toolkit.lp61Cx1_cx_sqrt_inv_2, cx_sin_2, cx_cos_2, Toolkit.lp61Cx1_cx_sqrt_3, Toolkit.lp61Cx1_cx_sqrt_inv_3, cx_sin_3, cx_cos_3, Toolkit.lp61Cx1_cx_sqrt_4, Toolkit.lp61Cx1_cx_sqrt_inv_4, cx_sin_4, cx_cos_4, Toolkit.lp61Cx1_cx_sqrt_5, Toolkit.lp61Cx1_cx_sqrt_inv_5, cx_sin_5, cx_cos_5, Toolkit.lp61Cx1_cx_sqrt_6, Toolkit.lp61Cx1_cx_sqrt_inv_6, cx_sin_6, cx_cos_6, Toolkit.lp61Cx1_cx_sqrt_7, Toolkit.lp61Cx1_cx_sqrt_inv_7, cx_sin_7, cx_cos_7, Toolkit.lp61Cx1_cx_sqrt_8, Toolkit.lp61Cx1_cx_sqrt_inv_8, cx_sin_8, cx_cos_8, Toolkit.lp61Cx1_cx_sqrt_9, Toolkit.lp61Cx1_cx_sqrt_inv_9, cx_sin_9, cx_cos_9, Toolkit.lp61Cx1_cx_sqrt_10, Toolkit.lp61Cx1_cx_sqrt_inv_10, cx_sin_10, cx_cos_10, Toolkit.lp61Cx1_cx_sqrt_11, Toolkit.lp61Cx1_cx_sqrt_inv_11, cx_sin_11, cx_cos_11, Toolkit.lp61Cx1_cx_sqrt_12, Toolkit.lp61Cx1_cx_sqrt_inv_12, cx_sin_12, cx_cos_12, FnC.sec, FnC.csc, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_eq_zero, ne_eq, one_div, inv_eq_zero, not_false_eq_true]; first | (norm_num; done) | (first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (norm_num [Real.sqrt_eq_zero']; done) | (positivity))) | (norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]; done))

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem squareTransfer_holds (C : Calc I) : listRule19_transfer.HoldsIn I := by
  show AntiderivRecHolds I "x" listRule19_transfer.conditions listRule19_transfer.body
    listRule19_transfer.result listRule19_transfer.integrals
  refine antiderivRec_lin2 C _ (Toolkit.Statements.numerator (.var "n")) (Toolkit.Statements.numerator (Toolkit.Statements.increment "n"))
    (Toolkit.Statements.offset "c" "d" "a" "b") (Toolkit.Statements.ratio "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [listRule19_transfer])
  norm_num [Cond.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [listRule19_transfer, Toolkit.Statements.linearParts_affine, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [listRule19_transfer, Toolkit.Statements.linearParts_affine, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [listRule19_transfer, Toolkit.Statements.linearParts_affine, Defined, eval, hn, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [listRule19_transfer, Toolkit.Statements.numerator, Toolkit.Statements.linearParts_affine, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hn, hp, Toolkit.affineTransfer_readNext hn, Toolkit.affineTransfer_readInv, hd, two]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ n h0.1]
  linear_combination (env "a" + env "b"*t) * (env "c" + env "d"*t)^n *
    (env "e" + env "f"*t)^p * Toolkit.exchange (env "c") _ (env "a") (env "b") t hd

theorem listRule19_transfer_real : listRule19_transfer.Holds .real :=
  squareTransfer_holds Calc.real

theorem listRule19_transfer_complex : listRule19_transfer.Holds .complex :=
  squareTransfer_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_1_1_3_r13 with NeQ[Multiply[b, d, Add[p, Multiply[-1, 1]]], 0]; NeQ[Multiply[b, d], 0] (numerically checked) -/
def listRule13_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r13_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 9078
  description := "rubi_1_1_1_3_r13 with NeQ[Multiply[b, d, Add[p, Multiply[-1, 1]]], 0]; NeQ[Multiply[b, d], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#13"

/-- rubi_1_1_1_3_r14 with NeQ[Multiply[Add[p, 1], Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0]; NeQ[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0] (numerically checked) -/
def listRule14_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r14_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)]
  priority := 9091
  description := "rubi_1_1_1_3_r14 with NeQ[Multiply[Add[p, 1], Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0]; NeQ[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#14"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample** to `listRule8_linearTimesTwoPowers`, in an interpretation where `2 ≠ 0`: at
`c = 1` and the other metavariables `0`, `n + p + 2 = 2 ≠ 0` and the integrand
is defined everywhere, but `(d f (n + p + 2))^(-1)` is not. -/
theorem linTwoPow_not (I : Interp 𝕜) (h2 : (2 : 𝕜) ≠ 0) :
    ¬ AntiderivRecHolds I "x" listRule8_linearTimesTwoPowers.conditions listRule8_linearTimesTwoPowers.body listRule8_linearTimesTwoPowers.result
      listRule8_linearTimesTwoPowers.integrals := by
  refine not_antiderivRecHolds_result (fun s => if s = "c" then 1 else 0) 0
    (by simp [listRule8_linearTimesTwoPowers, Cond.Holds, Defined, eval, h2]) (Eventually.of_forall fun _ => ?_)
    (fun _ w => w * eval I (Function.update (fun s => if s = "c" then 1 else 0) "x" 0) Toolkit.Statements.Helpers.twoPow)
    ?_ ?_
  · simp [listRule8_linearTimesTwoPowers, Defined, eval, Toolkit.integrationRec_toInt?_zero]
  · simp only [listRule8_linearTimesTwoPowers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact hasDerivAt_mul_const _
  · intro h
    simp only [listRule8_linearTimesTwoPowers, Defined, eval, Interp.toInt?_cast] at h
    simp [recEnv] at h

/-- counterexample: at c = 1 and the other metavariables 0 the condition n + p + 2 ≠ 0 holds and the integrand is defined everywhere, but (d f (n + p + 2))^(-1) is not (Lean theorems linTwoPow_counterexample_real and linTwoPow_counterexample_complex). The rule needs d ≠ 0 and f ≠ 0, which this migration does not add. -/
theorem listRule8_linearTimesTwoPowers_counterexample_real : ¬ listRule8_linearTimesTwoPowers.Holds .real :=
  linTwoPow_not Interp.real two_ne_zero

/-- counterexample: at c = 1 and the other metavariables 0 the condition n + p + 2 ≠ 0 holds and the integrand is defined everywhere, but (d f (n + p + 2))^(-1) is not (Lean theorems linTwoPow_counterexample_real and linTwoPow_counterexample_complex). The rule needs d ≠ 0 and f ≠ 0, which this migration does not add. -/
theorem listRule8_linearTimesTwoPowers_counterexample_complex : ¬ listRule8_linearTimesTwoPowers.Holds .complex :=
  linTwoPow_not Interp.complex two_ne_zero

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at c = 1, e = 1, f = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r2_counterexample_real and rubi1113r2_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule2_counterexample_real : ¬ listRule2.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" listRule2.conditions listRule2.body listRule2.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule2, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4])
    (Eventually.of_forall fun w => by simp [listRule2, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, ivm6, ivex2, ivexm6, ivexm1, ivexm4]) ?_
  intro h
  simp [listRule2, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at c = 1, e = 1, f = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r2_counterexample_real and rubi1113r2_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule2_counterexample_complex : ¬ listRule2.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" listRule2.conditions listRule2.body listRule2.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule2, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule2, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [listRule2, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at c = 1, e = 1, f = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r9_counterexample_real and rubi1113r9_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule9_counterexample_real : ¬ listRule9.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" listRule9.conditions listRule9.body listRule9.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [listRule9, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule9, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [listRule9, Defined, eval, Interp.real, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

/-- counterexample: at c = 1, e = 1, f = 1, n = 1, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r9_counterexample_real and rubi1113r9_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule9_counterexample_complex : ¬ listRule9.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" listRule9.conditions listRule9.body listRule9.result
  refine not_antiderivHoldsUnder (fun s => if s = "c" ∨ s = "e" ∨ s = "f" ∨ s = "n" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [listRule9, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4])
    (Eventually.of_forall fun w => by simp [listRule9, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] <;> first | positivity | norm_num [Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_ivm6, Toolkit.integrationRec13_ivex2, Toolkit.integrationRec13_ivexm6, Toolkit.integrationRec13_ivexm1, Toolkit.integrationRec13_ivexm4]) ?_
  intro h
  simp [listRule9, Defined, eval, Interp.complex, Toolkit.integrationRec13_iv0, Toolkit.integrationRec13_iv1, Toolkit.integrationRec13_iv2, Toolkit.integrationRec13_iv3, Toolkit.integrationRec13_iv4, Toolkit.integrationRec13_ivm1, Toolkit.integrationRec13_ivm2, Toolkit.integrationRec13_ivm3, Toolkit.integrationRec13_ivnat, Toolkit.integrationRec13_ivneg] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: with every metavariable 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorem rubi1113r19_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule19_counterexample_real : ¬ listRule19.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule19.conditions listRule19.body listRule19.result listRule19.integrals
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
  refine not_antiderivRecHolds_result (fun s => 0) (1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule19, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (1 : ℝ) - 1/16 < 1 by norm_num) (show (1 : ℝ) < 1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule19, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | norm_num))
    (fun h w => w * (((listRule19.integrals.lookup h).map (eval Interp.real (Function.update (fun s => 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp [listRule19, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | norm_num | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp only [listRule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [List.lookup]
    repeat' (first | exact hasDerivAt_mul_const _ | constructor)
  · intro h
    simp [listRule19, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12, recEnv] at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, d = -3, e = 4 and the other metavariables 0 the conditions hold and the integrand is defined near x = -1, but the integrand of the first integral in the result is not defined where it is evaluated for x = -1 (Lean theorem rubi1113r20_counterexample_real). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule20_counterexample_real : ¬ listRule20.Holds .real := by
  show ¬ AntiderivSubstHolds Interp.real "x" listRule20.conditions listRule20.body listRule20.result listRule20.integrals listRule20.substs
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
  refine not_antiderivSubstHolds_integrand (fun s => if s = "a" then (1 : ℝ) else if s = "d" then (-3 : ℝ) else if s = "e" then (4 : ℝ) else 0) (-1 : ℝ) ?_ (by
    first
      | (refine Eventually.of_forall fun w => ?_; simp [listRule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12] <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num)); done)
      | (filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) - 1/16 < -1 by norm_num) (show (-1 : ℝ) < -1 + 1/16 by norm_num)] with w hw
         obtain ⟨h1, h2⟩ := hw
         simp [listRule20, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]
         repeat' constructor
         all_goals first | positivity | linarith | nlinarith [h1, h2] | (intro h; nlinarith [h1, h2]) | (exact (Real.sqrt_pos.2 (by nlinarith [h1, h2])).ne') | (norm_num; done) | ((have hp : (0:ℝ) < w := by linarith); nlinarith [mul_inv_cancel₀ hp.ne', inv_pos.2 hp, h1, h2]) | ((have hn : w < 0 := by linarith); nlinarith [mul_inv_cancel₀ hn.ne, inv_lt_zero.2 hn, h1, h2]) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2], by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2, h1, h2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num)) ⟨_, List.mem_cons_self, ?_⟩
  · simp [listRule20, Cond.Holds, Defined, eval, Interp.real, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))
  · simp [listRule20, Defined, eval, Interp.real, substAt, List.lookup, ivm12, ivm11, ivm10, ivm9, ivm8, ivm7, ivm6, ivm5, ivm4, ivm3, ivm2, ivm1, iv0, iv1, iv2, iv3, iv4, iv5, iv6, iv7, iv8, iv9, iv10, iv11, iv12]  <;> (try first | positivity | (norm_num; done) | (intro h; nlinarith) | (refine ⟨by positivity, ?_⟩; norm_num; done) | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (simp only [OSR.Fn.csc, OSR.Fn.sec, one_div, ne_eq, inv_eq_zero, inv_nonneg, inv_pos, Real.sin_neg, Real.cos_neg, neg_eq_zero, neg_nonneg, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]; first | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne') | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).ne') | (exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | (exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, Real.pi_lt_d2], by linarith [Real.pi_gt_three, Real.pi_lt_d2]⟩).le) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne) | (exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_sub_two_pi]; exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le)) | (exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).ne')) | ((rw [← Real.sin_add_two_pi]; exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_three, Real.pi_lt_d2]) (by linarith [Real.pi_gt_three, Real.pi_lt_d2])).le))) | (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩) | (constructor <;> (first | exact ⟨(-12), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(-1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(0), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(1), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(2), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(3), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(4), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(5), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(6), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(7), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(8), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(9), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(10), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(11), (intValue?_eq _ _).2 (by norm_num)⟩ | exact ⟨(12), (intValue?_eq _ _).2 (by norm_num)⟩)) | (grind) | norm_num | (refine ⟨by positivity, ?_⟩; norm_num))

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- RUBI 1.1.1.3 #19 with the denominator required to be nonzero. -/
theorem integrationRec201_rubi1113r19Nondeg_holds (I : Interp K) :
    AntiderivRecHolds I "x" listRule19_nondegenerate.conditions listRule19_nondegenerate.body
      listRule19_nondegenerate.result listRule19_nondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" * env "f" * (env "n" + env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f"))
      (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))
      (by simp [listRule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule19_nondegenerate, Defined, eval, hkn, Toolkit.integrationRec201_int_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule19_nondegenerate, Defined, eval, hkp, Toolkit.integrationRec201_int_two] at h
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule19_nondegenerate.body →
      (n < 0 → env "c" + env "d" * w ≠ 0) ∧
      (p < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [listRule19_nondegenerate, Defined, eval, hkn, hkp, Toolkit.integrationRec201_int_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkn, hkp, Toolkit.integrationRec201_int_two]
    exact h
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [listRule19_nondegenerate, Defined, eval, recEnv, hkn1, hkp1, Toolkit.integrationRec201_int_neg_one, hd]
    exact ⟨fun h' => h.1 (by omega), fun h' => h.2 (by omega)⟩
  · simp only [listRule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (recEnv env (listRule19_nondegenerate.integrals.map (·.1)) Φ "x" w)
        listRule19_nondegenerate.result =
      (env "b" * (env "a" + env "b" * w) * (env "c" + env "d" * w) ^ (n + 1) *
        (env "e" + env "f" * w) ^ (p + 1) + Φ "I1" w) *
        (env "d" * env "f" * (env "n" + env "p" + 3))⁻¹ := by
      intro w
      simp [listRule19_nondegenerate, eval, recEnv, hkn1, hkp1, Toolkit.integrationRec201_int_neg_one]
      ring
    have hEF : eval I (Function.update env "x" t) listRule19_nondegenerate.body =
      (env "a" + env "b" * t) ^ 2 * (env "c" + env "d" * t) ^ n *
        (env "e" + env "f" * t) ^ p := by
      simp [listRule19_nondegenerate, eval, hkn, hkp, Toolkit.integrationRec201_int_two]
    rw [hEF, show (fun w => eval I (recEnv env (listRule19_nondegenerate.integrals.map (·.1)) Φ "x" w)
      listRule19_nondegenerate.result) = fun w =>
      (env "b" * (env "a" + env "b" * w) * (env "c" + env "d" * w) ^ (n + 1) *
        (env "e" + env "f" * w) ^ (p + 1) + Φ "I1" w) *
        (env "d" * env "f" * (env "n" + env "p" + 3))⁻¹ from funext hE]
    have hu : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hv : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hu1 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ n + 1 := hu.imp_right (by omega)
    have hv1 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ p + 1 := hv.imp_right (by omega)
    have hI : HasDerivAt (Φ "I1")
      ((env "c" + env "d" * t) ^ n * (env "e" + env "f" * t) ^ p *
        (env "a" ^ 2 * env "d" * env "f" * (env "n" + env "p" + 3) -
          env "b" * (env "b" * env "c" * env "e" + env "a" *
            (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1))) +
          env "b" * (env "a" * env "d" * env "f" * (env "n" + env "p" + 4) -
            env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) * t)) t := by
      simpa [listRule19_nondegenerate, eval, hkn, hkp, Toolkit.integrationRec201_int_two, sub_eq_add_neg] using hΦ
    refine ((((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).const_mul (env "b")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (n + 1) _ hu1)
        (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv1)
        (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).add hI |>.mul_const _ |>.congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.integrationRec201_zsucc _ _ hu, Toolkit.integrationRec201_zsucc _ _ hv]
    rw [hn, hp] at hd ⊢
    push_cast at hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination (env "c" + env "d" * t) ^ n * (env "e" + env "f" * t) ^ p *
      Toolkit.rubi1113r19_coefficient (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (n : K) (p : K) t

theorem listRule19_nondegenerate_real : listRule19_nondegenerate.Holds .real :=
  integrationRec201_rubi1113r19Nondeg_holds Interp.real

theorem listRule19_nondegenerate_complex : listRule19_nondegenerate.Holds .complex :=
  integrationRec201_rubi1113r19Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 2, c = 2, f = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r13_counterexample_real and rubi1113r13_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule13_counterexample_real : ¬ listRule13.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule13.conditions listRule13.body listRule13.result listRule13.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 2 else 0) (1 : ℝ) (by simp [listRule13, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule13, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule13.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 2 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule13, Defined, eval, Interp.real, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 2, c = 2, f = 2, p = 2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r13_counterexample_real and rubi1113r13_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule13_counterexample_complex : ¬ listRule13.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule13.conditions listRule13.body listRule13.result listRule13.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 2 else 0) (1 : ℂ) (by simp [listRule13, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule13, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule13.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "a" ∨ s = "c" ∨ s = "f" ∨ s = "p" then 2 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule13, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule13, Defined, eval, Interp.complex, Toolkit.integrationRec3_iv0, Toolkit.integrationRec3_iv1, Toolkit.integrationRec3_iv2, Toolkit.integrationRec3_iv3, Toolkit.integrationRec3_iv4, Toolkit.integrationRec3_ivm1, Toolkit.integrationRec3_ivm2, Toolkit.integrationRec3_ivm3, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.3 #2 when d f (n + p + 2) ≠ 0 -/
def listRule2_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r2_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)]
  priority := 7130
  description := "RUBI 1.1.1.3 #2 when d f (n + p + 2) ≠ 0"
  provenance := S1.Helpers.integrationRec41_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #2** with `d f (n + p + 2) ≠ 0`. -/
theorem rubi1113r2Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule2_nondegenerate.conditions listRule2_nondegenerate.body
      listRule2_nondegenerate.result := by
  intro env hc t hF
  have hK : env "d" * env "f" * (env "n" + env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : env "a" * env "d" * env "f" * (env "n" + env "p" + 2) +
      -1 * env "b" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [listRule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule2_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule2_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule2_nondegenerate.body →
      (j < 0 → env "c" + env "d" * w ≠ 0) ∧ (q < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [listRule2_nondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → env "c" + env "d" * w ≠ 0) → (q < 0 → env "e" + env "f" * w ≠ 0) →
      Defined I (Function.update env "x" w) listRule2_nondegenerate.result := by
    intro w h1 h2
    simp [listRule2_nondegenerate, Defined, eval, hkn1, hkp1, Toolkit.integrationRec41_toInt?_neg_one, hK]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) listRule2_nondegenerate.result =
        env "b" * ((env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1)) *
          (env "d" * env "f" * (env "n" + env "p" + 2))⁻¹ := by
      intro w
      simp [listRule2_nondegenerate, eval, hkn1, hkp1, Toolkit.integrationRec41_toInt?_neg_one, mul_assoc]
    have hEF : eval I (Function.update env "x" t) listRule2_nondegenerate.body =
        (env "a" + env "b" * t) * (env "c" + env "d" * t) ^ j * (env "e" + env "f" * t) ^ q := by
      simp [listRule2_nondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule2_nondegenerate.result) =
        fun w => env "b" * ((env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1)) *
          (env "d" * env "f" * (env "n" + env "p" + 2))⁻¹ from funext hE]
    have hC : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hC0 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hE1 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hE0 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC)
      (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hE1)
        (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).const_mul
          (env "b")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec41_zpow_succ_of _ _ hC0, Toolkit.integrationRec41_zpow_succ_of _ _ hE0]
    generalize (env "c" + env "d" * t) ^ j = X
    generalize (env "e" + env "f" * t) ^ q = Y
    rw [hn, hp] at hK heq ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hK]
    linear_combination (-(X * Y)) * heq

theorem listRule2_nondegenerate_real : listRule2_nondegenerate.Holds .real :=
  rubi1113r2Nondeg_holds Interp.real

theorem listRule2_nondegenerate_complex : listRule2_nondegenerate.Holds .complex :=
  rubi1113r2Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.3 #9 when d^2 f^2 (n + p + 2) (n + p + 3) ≠ 0 -/
def listRule9_nondegenerate : CRule where
  id := "integration.rubi_1_1_1_3_r9_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)]
  priority := 7240
  description := "RUBI 1.1.1.3 #9 when d^2 f^2 (n + p + 2) (n + p + 3) ≠ 0"
  provenance := S1.Helpers.integrationRec45_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #9** with `d² f² (n + p + 2) (n + p + 3) ≠ 0`. -/
theorem rubi1113r9Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule9_nondegenerate.conditions listRule9_nondegenerate.body listRule9_nondegenerate.result := by
  intro env hc t hF
  have hW : (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)) (by simp [listRule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec45_toInt?_two] using h
  have h1 : env "d" * env "f" * (env "n" + env "p" + 2) * (env "a" ^ 2 * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "b" * env "c" * env "e" + env "a" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)))) + -1 * env "b" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)) * (env "a" * env "d" * env "f" * (env "n" + env "p" + 4) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [listRule9_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.integrationRec45_toInt?_two] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule9_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule9_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule9_nondegenerate.body →
      (j < 0 → (env "c" + env "d" * w) ≠ 0) ∧ (q < 0 → (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [listRule9_nondegenerate, Defined, eval, hkn, hkp, Toolkit.integrationRec45_toInt?_two] at h
    tauto
  have hDG : ∀ w, (j < 0 → (env "c" + env "d" * w) ≠ 0) → (q < 0 → (env "e" + env "f" * w) ≠ 0) →
      Defined I (Function.update env "x" w) listRule9_nondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [listRule9_nondegenerate, Defined, eval, hkn1, hkp1, Toolkit.integrationRec45_toInt?_neg_one, Toolkit.integrationRec45_toInt?_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩,
      ⟨⟨fun h0 => hW'.1.1.1 (by rw [h0]; ring), fun h0 => hW'.1.1.2 (by rw [h0]; ring)⟩,
        hW'.1.2⟩, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) listRule9_nondegenerate.result =
        env "b" * (env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1) * ((2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) + (env "b" * env "d" * env "f" * (env "n" + env "p" + 2)) * w) * (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3))⁻¹ := by
      intro w
      simp [listRule9_nondegenerate, eval, hkn1, hkp1, Toolkit.integrationRec45_toInt?_neg_one, Toolkit.integrationRec45_toInt?_two]
    have hEF : eval I (Function.update env "x" t) listRule9_nondegenerate.body =
        (env "a" + env "b" * t) ^ 2 * (env "c" + env "d" * t) ^ j * (env "e" + env "f" * t) ^ q := by
      simp [listRule9_nondegenerate, eval, hkn, hkp, Toolkit.integrationRec45_toInt?_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) listRule9_nondegenerate.result) =
        fun w => env "b" * (env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1) * ((2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) + (env "b" * env "d" * env "f" * (env "n" + env "p" + 2)) * w) * (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3))⁻¹ from funext hE]
    have hC : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hE1 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hE0 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC)
      (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))).const_mul (env "b")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hE1)
          (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).mul
        (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "f" * (env "n" + env "p" + 2))).const_add (2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.integrationRec45_zpow_succ_of _ _ hC0, Toolkit.integrationRec45_zpow_succ_of _ _ hE0]
    generalize (env "c" + env "d" * t) ^ j = X
    generalize (env "e" + env "f" * t) ^ q = Y
    simp only [hn, hp] at h1 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (-(X * Y)) * h1

theorem listRule9_nondegenerate_real : listRule9_nondegenerate.Holds .real :=
  rubi1113r9Nondeg_holds Interp.real

theorem listRule9_nondegenerate_complex : listRule9_nondegenerate.Holds .complex :=
  rubi1113r9Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = 1, c = -2, e = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r14_counterexample_real and rubi1113r14_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule14_counterexample_real : ¬ listRule14.Holds .real := by
  show ¬ AntiderivRecHolds Interp.real "x" listRule14.conditions listRule14.body listRule14.result listRule14.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "p" then -2 else if s = "a" ∨ s = "e" then 1 else 0) (1 : ℝ) (by simp [listRule14, Cond.Holds, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule14, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule14.integrals.lookup h).map (eval Interp.real (Function.update (fun s => if s = "c" ∨ s = "p" then -2 else if s = "a" ∨ s = "e" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [listRule14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule14, Defined, eval, Interp.real, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

/-- counterexample: at a = 1, c = -2, e = 1, p = -2 and the other metavariables 0 the conditions hold and the integrand is defined everywhere, but the result is not defined at x = 1 (Lean theorems rubi1113r14_counterexample_real and rubi1113r14_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem listRule14_counterexample_complex : ¬ listRule14.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" listRule14.conditions listRule14.body listRule14.result listRule14.integrals
  refine not_antiderivRecHolds_result (fun s => if s = "c" ∨ s = "p" then -2 else if s = "a" ∨ s = "e" then 1 else 0) (1 : ℂ) (by simp [listRule14, Cond.Holds, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (Eventually.of_forall fun w => by simp [listRule14, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg] <;> first | positivity | norm_num)
    (fun h w => w * (((listRule14.integrals.lookup h).map (eval Interp.complex (Function.update (fun s => if s = "c" ∨ s = "p" then -2 else if s = "a" ∨ s = "e" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [listRule14, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [listRule14, Defined, eval, Interp.complex, Toolkit.integrationRec5_iv0, Toolkit.integrationRec5_iv1, Toolkit.integrationRec5_iv2, Toolkit.integrationRec5_iv3, Toolkit.integrationRec5_iv4, Toolkit.integrationRec5_ivm1, Toolkit.integrationRec5_ivm2, Toolkit.integrationRec5_ivm3, Toolkit.integrationRec5_ivnat, Toolkit.integrationRec5_ivneg, recEnv] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem toInt?_four (I : Interp 𝕜) : I.toInt? (4 : 𝕜) = some 4 :=
  (I.toInt?_eq _ _).2 (by simp)

/-- **1.1.1.3 #13** with `b d (p - 1) ≠ 0` and `p > 1`: `f² (a + b x) (c + d x) + R(x) = b d (e + f x)²`. -/
theorem rubi1113r13Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule13_nondegenerate.conditions listRule13_nondegenerate.body listRule13_nondegenerate.result listRule13_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "b" * env "d" * (env "p" + -1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [listRule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [listRule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [listRule13_nondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule13_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk : 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [hp] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule13_nondegenerate.body →
      (k < 0 → (env "e" + env "f" * w) ≠ 0) ∧ (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [listRule13_nondegenerate, Defined, eval, hkp, Toolkit.integrationRec58_toInt?_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  have e1 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, e2, e2', Toolkit.integrationRec58_toInt?_neg_one, Toolkit.integrationRec58_toInt?_two, h2', h3']
    first | done | omega | (intro h; omega) | tauto
  · exact Eventually.of_forall fun w => by
      have hW1' := hW1
      simp only [ne_eq, mul_eq_zero, not_or] at hW1'
      obtain ⟨⟨hb, hd⟩, hp1⟩ := hW1'
      simp [listRule13_nondegenerate, Defined, eval, recEnv, e1, e1', Toolkit.integrationRec58_toInt?_neg_one, hb, hd, hp1]
      first | done | exact fun h => absurd h (by omega) | (intro h; omega) | tauto
  · simp only [listRule13_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * env "d" * env "e" ^ 2 + -1 * env "a" * env "c" * env "f" ^ 2 + env "f" * (2 * env "b" * env "d" * env "e" + -1 * env "b" * env "c" * env "f" + -1 * env "a" * env "d" * env "f") * t) * (env "e" + env "f" * t) ^ (k - 2) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, e2, e2', Toolkit.integrationRec58_toInt?_neg_one, Toolkit.integrationRec58_toInt?_two]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule13_nondegenerate.body = (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [listRule13_nondegenerate, eval, hkp, Toolkit.integrationRec58_toInt?_neg_one]
    set u1 := (env "b" * env "d" * (env "p" + -1))⁻¹ with hu1_def
    set u2 := (env "b" * env "d")⁻¹ with hu2_def
    have hU1 : (env "b" * env "d" * (env "p" + -1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b" * env "d") * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (listRule13_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule13_nondegenerate.result) =
        fun w => env "f" * (env "e" + env "f" * w) ^ (k - 1) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [listRule13_nondegenerate, eval, recEnv, e1, e1', Toolkit.integrationRec58_toInt?_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp | tauto
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (Or.inr (by omega))) hlin).const_mul (env "f")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hE2 : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 2) * (env "e" + env "f" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; push_cast; ring
    rw [hE2]
    have hP : ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ht.2.1 ht.2.2)
    generalize (env "e" + env "f" * t) ^ (k - 2) = Z
    generalize ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = Pi at hP ⊢
    clear_value u1 u2
    simp only [hp] at hU1 ⊢
    push_cast
    linear_combination Z * ((-(env "f" ^ 2 * ((k : 𝕜) - 1) * u1)) * hP +
      (Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * u2) * hU1 +
      (Pi * (env "e" + env "f" * t) ^ 2 - Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((k : 𝕜) - 1) * u1) * hU2)

theorem listRule13_nondegenerate_real : listRule13_nondegenerate.Holds .real :=
  rubi1113r13Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule13_nondegenerate_complex : listRule13_nondegenerate.Holds .complex :=
  rubi1113r13Nondeg_holds Interp.complex Interp.complex_lt_rat

/-- **1.1.1.3 #14** with `(p + 1) (b e - a f) (d e - c f) ≠ 0` and `p < -1`: `f² (a + b x) (c + d x) + R(x) (e + f x) = (b e - a f) (d e - c f)`. -/
theorem rubi1113r14Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" listRule14_nondegenerate.conditions listRule14_nondegenerate.body listRule14_nondegenerate.result listRule14_nondegenerate.integrals := by
  intro env hc t hF
  have hW1 : ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)) (by simp [listRule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW2 : ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)) (by simp [listRule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [listRule14_nondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule14_nondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk : k < -1 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [hp] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule14_nondegenerate.body →
      (k < 0 → (env "e" + env "f" * w) ≠ 0) ∧ (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [listRule14_nondegenerate, Defined, eval, hkp, Toolkit.integrationRec58_toInt?_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  have e1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, e1, Toolkit.integrationRec58_toInt?_neg_one, h2', h3']
    first | done | exact fun h => h1' (by omega) | exact ⟨fun h => h1' (by omega), by simpa using hbe, by simpa using hde⟩ | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    have hW1' := hW1
    simp only [ne_eq, mul_eq_zero, not_or] at hW1'
    obtain ⟨⟨hp1, hbe⟩, hde⟩ := hW1'
    simp [listRule14_nondegenerate, Defined, eval, recEnv, e1, Toolkit.integrationRec58_toInt?_neg_one, hp1, hbe, hde]
    first | done | exact fun h => h1' (by omega) | exact ⟨fun h => h1' (by omega), by simpa using hbe, by simpa using hde⟩ | tauto
  · simp only [listRule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * env "d" * env "e" + -1 * env "b" * env "c" * env "f" + -1 * env "a" * env "d" * env "f" + -1 * env "b" * env "d" * env "f" * t) * (env "e" + env "f" * t) ^ (k + 1) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, e1, Toolkit.integrationRec58_toInt?_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) listRule14_nondegenerate.body = (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [listRule14_nondegenerate, eval, hkp, Toolkit.integrationRec58_toInt?_neg_one]
    set u1 := ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f"))⁻¹ with hu1_def
    set u2 := ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f"))⁻¹ with hu2_def
    have hU1 : ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (recEnv env (listRule14_nondegenerate.integrals.map (·.1)) Φ "x" w) listRule14_nondegenerate.result) =
        fun w => env "f" * (env "e" + env "f" * w) ^ (k + 1) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [listRule14_nondegenerate, eval, recEnv, e1, Toolkit.integrationRec58_toInt?_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp | tauto
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hE0 : (env "e" + env "f" * t) ≠ 0 := ht.1 (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hE0)) hlin).const_mul (env "f")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.integrationRec58_zpow_succ_of _ _ (Or.inl hE0)]
    have hP : ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ht.2.1 ht.2.2)
    generalize (env "e" + env "f" * t) ^ k = Y
    generalize ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = Pi at hP ⊢
    clear_value u1 u2
    simp only [hp] at hU1 ⊢
    push_cast
    linear_combination Y * ((-(env "f" ^ 2 * ((k : 𝕜) + 1) * u1)) * hP +
      (Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * u2) * hU1 +
      (Pi - Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((k : 𝕜) + 1) * u1) * hU2)

theorem listRule14_nondegenerate_real : listRule14_nondegenerate.Holds .real :=
  rubi1113r14Nondeg_holds Interp.real Interp.real_lt_rat

theorem listRule14_nondegenerate_complex : listRule14_nondegenerate.Holds .complex :=
  rubi1113r14Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem integrationRec93_linTwoPowNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" listRule8_linearTimesTwoPowersNondegenerate.conditions listRule8_linearTimesTwoPowersNondegenerate.body listRule8_linearTimesTwoPowersNondegenerate.result listRule8_linearTimesTwoPowersNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [listRule8_linearTimesTwoPowersNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)) (by simp [listRule8_linearTimesTwoPowersNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.integrationRec93_toInt?_two] at hN1
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule8_linearTimesTwoPowersNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule8_linearTimesTwoPowersNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e_n1 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [listRule8_linearTimesTwoPowersNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [listRule8_linearTimesTwoPowersNondegenerate, Defined, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_n, hk_p, e_n1, e_p1] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [listRule8_linearTimesTwoPowersNondegenerate, Defined, eval, recEnv, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_n, hk_p, e_n1, e_p1, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [listRule8_linearTimesTwoPowersNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [listRule8_linearTimesTwoPowersNondegenerate, Defined, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_n, hk_p, e_n1, e_p1] at hw
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · left; tauto
      · right; omega
    have hC1 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hE0 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hE1 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d" * 1) t := ((hasDerivAt_id' t).const_mul _).const_add _
    have hEd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f" * 1) t := ((hasDerivAt_id' t).const_mul _).const_add _
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC1) hCd
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) hEd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (listRule8_linearTimesTwoPowersNondegenerate.integrals.map (·.1)) Φ "x" w) listRule8_linearTimesTwoPowersNondegenerate.result) =
        fun w => ((((env "b" * (env "c" + (env "d" * w)) ^ (j + 1)) * (env "e" + (env "f" * w)) ^ (k + 1)) * ((env "d" * env "f") * ((env "n" + env "p") + 2))⁻¹) + ((((((env "a" * env "d") * env "f") * ((env "n" + env "p") + 2)) + (((-1) * env "b") * (((env "d" * env "e") * (env "n" + 1)) + ((env "c" * env "f") * (env "p" + 1))))) * ((env "d" * env "f") * ((env "n" + env "p") + 2))⁻¹) * Φ "I1" w)) := by
      funext w
      simp [listRule8_linearTimesTwoPowersNondegenerate, eval, recEnv, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_n, hk_p, e_n1, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hCp.const_mul _).mul hEp).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.integrationRec93_zpow_succ_of _ _ hC0]
    try rw [Toolkit.integrationRec93_zpow_succ_of _ _ hE0]
    simp [listRule8_linearTimesTwoPowersNondegenerate, eval, Toolkit.integrationRec93_toInt?_neg_one, Toolkit.integrationRec93_toInt?_two, hk_n, hk_p, e_n1, e_p1]
    simp only [h_n, h_p] at *
    push_cast
    first | (field_simp; ring) | (trace_state; sorry)

theorem listRule8_linearTimesTwoPowersNondegenerate_real : listRule8_linearTimesTwoPowersNondegenerate.Holds .real := integrationRec93_linTwoPowNondeg_holds Interp.real

theorem listRule8_linearTimesTwoPowersNondegenerate_complex : listRule8_linearTimesTwoPowersNondegenerate.Holds .complex := integrationRec93_linTwoPowNondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.3 #6 fails over `ℝ` at `some = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule6_fractional_counterexample_real : ¬listRule6.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule6 h (by simp [listRule6, List.lookup])
    (fun s => if s = "some" then 0 else if s = "p" then -2 else 1)
    (by real_defined [listRule6])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule6, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule6] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.1.3 #12 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule12_fractional_counterexample_real : ¬listRule12.HoldsF .real := by
  show ¬Toolkit.rubi1113r12.HoldsF .real
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    Toolkit.rubi1113r12 h (by simp [Toolkit.rubi1113r12, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [Toolkit.rubi1113r12])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [Toolkit.rubi1113r12, h0, h0.ne', pow_pos h0 2])
  real_defined [Toolkit.rubi1113r12] at hΦ

/-- 1.1.1.3 #22 fails over `ℝ` at `m = -2`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule22_fractional_counterexample_real : ¬listRule22.HoldsF .real := by
  intro h
  have hΦ := plain_defined
    listRule22 h
    (fun s => if s = "m" ∨ s = "n" then -2 else 1)
    (by real_defined [listRule22])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule22, h0, h0.ne', pow_pos h0 2])
  real_defined [listRule22] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.1.3 #15 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem listRule15_fractional_counterexample_real : ¬listRule15.HoldsF .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := rec_defined
    listRule15 h (by simp [listRule15, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [listRule15, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [listRule15, h0, h0.ne', pow_pos h0 2, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats])
  real_defined [listRule15, S1.section1StatedCounterexamplesE_halves, S1.section1StatedCounterexamplesE_rats] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #3: rewriting as the same integral. -/
theorem rubi1113r3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule3.conditions
      listRule3.body listRule3.result
      listRule3.integrals := by
  intro env hcs t hF
  simp [listRule3, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule3_fractional_real : listRule3.HoldsF .real :=
  rubi1113r3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule3_fractional_complex : listRule3.HoldsF .complex :=
  rubi1113r3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #4: rewriting as the same integral. -/
theorem rubi1113r4_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule4.conditions
      listRule4.body listRule4.result
      listRule4.integrals := by
  intro env hcs t hF
  simp [listRule4, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule4_fractional_real : listRule4.HoldsF .real :=
  rubi1113r4_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule4_fractional_complex : listRule4.HoldsF .complex :=
  rubi1113r4_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #11: rewriting as the same integral. -/
theorem rubi1113r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule11.conditions
      listRule11.body listRule11.result
      listRule11.integrals := by
  intro env hcs t hF
  simp [listRule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule11_fractional_real : listRule11.HoldsF .real :=
  rubi1113r11_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule11_fractional_complex : listRule11.HoldsF .complex :=
  rubi1113r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #17: rewriting as the same integral. -/
theorem rubi1113r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule17.conditions
      listRule17.body listRule17.result
      listRule17.integrals := by
  intro env hcs t hF
  simp [listRule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem listRule17_fractional_real : listRule17.HoldsF .real :=
  rubi1113r17_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule17_fractional_complex : listRule17.HoldsF .complex :=
  rubi1113r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.1.3 #1: `(a + b x)^m (c + d x)^m = (a c + b d x²)^m` for an integer `m`, where
`b c + a d = 0`. -/
theorem listRule1_fractional_real : listRule1.HoldsF .real := by
  have K := PowerCalc.real
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" listRule1.conditions
    listRule1.body listRule1.result
      listRule1.integrals
  intro env hcs t hF
  simp [listRule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "e" = e, env "f" = f at *
  simp only [K.pow_two, S1.section1StatedRewrites_pow_r, S1.section1StatedRewrites_def_r] at *
  obtain ⟨hbc, hnm, ⟨k, hk⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk
  subst hnm
  subst hk
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have e1 : ∀ x : ℝ, a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := fun x => by
    linear_combination (-x) * hbc
  have hP : ∀ᶠ x in 𝓝 t, a * c + b * d * x ^ 2 ≠ 0 := (hA.and hC).mono fun x h => by
    rw [e1]
    exact mul_ne_zero (S1_1.ne_of_def h.1) (S1_1.ne_of_def h.2)
  refine ⟨⟨hP.mono fun x h => Or.inr ⟨h, k, rfl⟩, hE⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e1]
  simp only [Real.rpow_intCast]
  rw [mul_zpow]

end

section
open OSR OSR.Calculus

/-- `rubi1113r6` with the conditions `f ≠ 0` and `c f - d e ≠ 0`. -/
def listRule6_nondegenerate : CRule :=
  { listRule6 with
    id := listRule6.id ++ "_nondegenerate"
    conditions := listRule6.conditions ++ [.ne (.var "f") (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "d") (.var "e")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #6: raising `p` by 1. -/
theorem rubi1113r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" listRule6_nondegenerate.conditions
      listRule6_nondegenerate.body
        listRule6_nondegenerate.result
      listRule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule6_nondegenerate, listRule6, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => e + f * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : c * f + -(d * e) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem listRule6_nondegenerate_fractional_real : listRule6_nondegenerate.HoldsF .real :=
  rubi1113r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real S1_1.section1StatedVariantProofsA_real_ord

theorem listRule6_nondegenerate_fractional_complex : listRule6_nondegenerate.HoldsF
  .complex :=
  rubi1113r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex S1_1.section1StatedVariantProofsA_complex_ord

end

section
open OSR OSR.Calculus

/-- `rubi1113r15` with the condition `b c - a d ≠ 0`. -/
def listRule15_nondegenerate : CRule :=
  { listRule15 with
    id := listRule15.id ++ "_nondegenerate"
    conditions := listRule15.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #15: splitting into two integrals. -/
theorem rubi1113r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule15_nondegenerate.conditions
      listRule15_nondegenerate.body
        listRule15_nondegenerate.result
      listRule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule15_nondegenerate, listRule15, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize P.pow (e + f * t) p = W1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem listRule15_nondegenerate_fractional_real : listRule15_nondegenerate.HoldsF .real
  :=
  rubi1113r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule15_nondegenerate_fractional_complex : listRule15_nondegenerate.HoldsF
  .complex :=
  rubi1113r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.decrement _root_.OSR.Toolkit.Statements.linearParts_affine _root_.OSR.Toolkit.Statements.raised
  _root_.OSR.Toolkit.Statements.linearParts_pair _root_.OSR.Toolkit.Statements.inverse _root_.OSR.Toolkit.Statements.primitive _root_.OSR.Toolkit.Statements.slope
  _root_.OSR.Toolkit.Statements.linearParts_residual _root_.OSR.Toolkit.Statements.linearParts_coeff _root_.OSR.Rubi.S1_1_1_3.listRule30_parts _root_.OSR.Toolkit.Statements.linearSplit_rest
  _root_.OSR.Toolkit.Statements.result _root_.OSR.Toolkit.Statements.residuals _root_.OSR.Toolkit.Statements.three _root_.OSR.Toolkit.Statements.lowerMiddle
  _root_.OSR.Rubi.S1_1_1_3.lowerFirst _root_.OSR.Toolkit.Statements.numerator
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #2: a linear factor times two powers, when the remaining integral vanishes. -/
theorem rubi1113r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule2_nondegenerate.conditions
      listRule2_nondegenerate.body
      listRule2_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule2_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine hCi.self_of_nhds).mul
    (K.hasDerivAt_affine hEi.self_of_nhds)).const_mul (b * (d * f * (n + p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_eq (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem listRule2_nondegenerate_fractional_real : listRule2_nondegenerate.HoldsF .real :=
  rubi1113r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule2_nondegenerate_fractional_complex : listRule2_nondegenerate.HoldsF .complex :=
  rubi1113r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #9: the square of a linear factor times two powers, when the remaining integral vanishes. -/
theorem rubi1113r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" listRule9_nondegenerate.conditions
      listRule9_nondegenerate.body
      listRule9_nondegenerate.result := by
  intro env hcs t hF
  simp [listRule9_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, ⟨⟨hd2, hf2⟩, hs⟩, hr⟩ := hcs
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  have hf : f ≠ 0 := fun h => hf2 (by simp [h])
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have hL := ((hasDerivAt_id' t).const_mul (b * d * f * (n + p + 2))).const_add
    (2 * a * d * f * (n + p + 3) - b * (d * e * (n + 2) + c * f * (p + 2)))
  have h := (((K.hasDerivAt_affine hCi.self_of_nhds).mul
    (K.hasDerivAt_affine hEi.self_of_nhds)).mul hL).const_mul
    (b * (d ^ 2 * f ^ 2 * (n + p + 2) * (n + p + 3))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem listRule9_nondegenerate_fractional_real : listRule9_nondegenerate.HoldsF .real :=
  rubi1113r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule9_nondegenerate_fractional_complex : listRule9_nondegenerate.HoldsF .complex :=
  rubi1113r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #13: one division step, lowering the exponent of `e + f x`. -/
theorem rubi1113r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule13_nondegenerate.conditions
      listRule13_nondegenerate.body
      listRule13_nondegenerate.result listRule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule13_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hb, hd⟩, hp⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  have hEj := hE.mono fun x hx => K.defined_add_int (-2) hx
  push_cast at hEj
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine hEi.self_of_nhds).const_mul (f * (b * d * (p + -1))⁻¹)).add
    (h1.const_mul ((b * d)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (-1) hE0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-2) hE0
    (show p + -2 = p + ((-2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  ring

theorem listRule13_nondegenerate_fractional_real : listRule13_nondegenerate.HoldsF .real :=
  rubi1113r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule13_nondegenerate_fractional_complex : listRule13_nondegenerate.HoldsF .complex :=
  rubi1113r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #14: one division step, raising the exponent of `e + f x`. -/
theorem rubi1113r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule14_nondegenerate.conditions
      listRule14_nondegenerate.body
      listRule14_nondegenerate.result listRule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [listRule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hp, hr⟩, hs⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine hEi.self_of_nhds).const_mul
    (f * ((p + 1) * (b * e + -(a * f)) * (d * e + -(c * f)))⁻¹)).add
    (h1.const_mul (((b * e + -(a * f)) * (d * e + -(c * f)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq (1) hE0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  generalize hr' : b * e + -(a * f) = r at hr ⊢
  generalize hs' : d * e + -(c * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE, ← hr', ← hs']
  ring

theorem listRule14_nondegenerate_fractional_real : listRule14_nondegenerate.HoldsF .real :=
  rubi1113r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule14_nondegenerate_fractional_complex : listRule14_nondegenerate.HoldsF .complex :=
  rubi1113r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #19: one factor `a + b x = (a - c b / d) + (b / d) (c + d x)` is transferred. -/
theorem squareTransfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" listRule19_transfer.conditions
      listRule19_transfer.body
      listRule19_transfer.result listRule19_transfer.integrals := by
  intro env hcs t hF
  simp [listRule19_transfer, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a - c * (b * d⁻¹))).add (h2.const_mul (b * d⁻¹)) using 1
  rw [K.pow_eq (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem listRule19_transfer_fractional_real : listRule19_transfer.HoldsF .real :=
  squareTransfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem listRule19_transfer_fractional_complex : listRule19_transfer.HoldsF .complex :=
  squareTransfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

end OSR.Rubi.S1_1_1_3
