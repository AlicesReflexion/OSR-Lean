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
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LiteralSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_5

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.split_linear_factor_binomial` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem binomial_splitBinomial_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule10.conditions rule10.body
      rule10.result rule10.integrals := by
  intro env hcs t hF
  simp [rule10, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  refine ⟨⟨⟨hN, hA⟩, hN, hC⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul e).add (h2.const_mul f) using 1
  ring

theorem rule10_fractional_real : rule10.HoldsF .real :=
  binomial_splitBinomial_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  binomial_splitBinomial_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r7 with non-degeneracy conditions (numerically checked) -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12105
  description := "RUBI 1.1.3.5 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#7"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_5_r7_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem rubi1135r7Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result rule6_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule6_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, ⟨⟨ha, hn⟩, hbc⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN,
      hC.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨⟨ha, hn⟩, hbc⟩, hp⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hn) hbc) hp)
  convert (((((hasDerivAt_id' t).const_mul (a * f + -(b * e))).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hC0))).mul_const
      (P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1))).add
    (hΦ.const_mul (P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1))) using 1
  generalize P.pow (a * n * (b * c + -(a * d)) * (p + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) q = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * Y * (e + f * (T * t)))) * hi

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  rubi1135r7Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  rubi1135r7Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r8 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r8_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "n")) (.var "q")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.var "q") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0)]
  priority := 12124
  description := "RUBI 1.1.3.5 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#8"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_5_r8_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem rubi1135r8Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨-, -, hb, hs⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA⟩, hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, Or.inl ⟨hb, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hs)
  convert (((((hasDerivAt_id' t).const_mul f).mul
    (K.hasDerivAt_binomial1 hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial1 hN0 hC0)).mul_const (P.pow (b * (n * (p + q + 1) + 1)) (-1))).add
    (hΦ.const_mul (P.pow (b * (n * (p + q + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + q + 1) + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) (q - 1) = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * (Y * (c + d * (T * t))) * (e + f * (T * t)))) * hi

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi1135r8Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi1135r8Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_1_1_3_5_r30 with NeQ[b, 0] (numerically checked) -/
def rule11_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r30_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9047
  description := "rubi_1_1_3_5_r30 with NeQ[b, 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#30"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_5_r30_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem binomial_rubi1135r30Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule11_nondegenerate.conditions rule11_nondegenerate.body
      rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule11_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩,
    ⟨hN, hE⟩⟩, ⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩, ⟨hN, hE⟩⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  have hi := K.mul_pow_neg_one hb
  convert (h1.const_mul (d * P.pow b (-1))).add (h2.const_mul ((b * c + -(a * d)) * P.pow b (-1))) using 1
  generalize P.pow b (-1) = Di at hi ⊢
  simp only [← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) (q - 1) = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z * (c + d * P.pow t n))) * hi

theorem rule11_nondegenerate_fractional_real : rule11_nondegenerate.HoldsF .real :=
  binomial_rubi1135r30Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule11_nondegenerate_fractional_complex : rule11_nondegenerate.HoldsF .complex :=
  binomial_rubi1135r30Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r31 with non-degeneracy conditions (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r31_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p", "r"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ge (.int (-1)) (.var "q"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 18029
  description := "RUBI 1.1.3.5 #31"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_5_r31_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem rubi1135r31Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions rule12_nondegenerate.body
      rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hD⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_one hv⟩⟩, ⟨hN, hE⟩⟩,
    ⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC⟩⟩, ⟨hN, hE⟩⟩⟩, fun Φ h1 h2 => ⟨Or.inl hD, ?_⟩⟩
  have hi := K.mul_pow_neg_one hD
  convert (h1.const_mul (b * P.pow (b * c + -(a * d)) (-1))).add
    ((h2.const_mul (d * P.pow (b * c + -(a * d)) (-1))).neg) using 1
  generalize P.pow (b * c + -(a * d)) (-1) = Di at hi ⊢
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) q = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z)) * hi

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi1135r31Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi1135r31Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.IntegrationNum1

theorem splitFraction (a b e f y R : ℝ) (hb : b ≠ 0) (hA : a+b*y ≠ 0) :
    (e+f*y)*((a+b*y)*R)⁻¹ =
    f*b⁻¹*R⁻¹ + (b*e-a*f)*b⁻¹*((a+b*y)*R)⁻¹ := by
  have h : (e+f*y)*(a+b*y)⁻¹ = f*b⁻¹ + (b*e-a*f)*b⁻¹*(a+b*y)⁻¹ := by
    generalize hbase : a+b*y = U at hA ⊢
    field_simp [hb, hA]
    linear_combination f*hbase
  simp only [mul_inv_rev]
  linear_combination R⁻¹*h

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 9506
  description := "RUBI 1.1.3.5 #3"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#3"

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
open OSR.IntegrationNum1

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  refine antiderivRec_lin2_def (I := Interp.real) rule3_nondegenerate.body
    (rule3_nondegenerate.integrals[0]!).2 (rule3_nondegenerate.integrals[1]!).2
    (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1))))
    (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))
      (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hm1 : Interp.real.toInt? (-1 : ℝ) = some (-1) :=
    (Interp.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hb0]
  · simp [Defined, eval, hm1, hb0]
  · filter_upwards [hF] with w hw
    simp [rule3_nondegenerate, Defined, eval, hm1] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rule3_nondegenerate, Defined, eval, hm1] at hw ⊢
    tauto
  · simp [rule3_nondegenerate, eval, hm1]
    have hD := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, hm1] at hD
    obtain ⟨n, hn, _⟩ := hD.1
    simp only [hn] at hD ⊢
    have hA : env "a" + env "b" * t ^ n ≠ 0 := by
      tauto
    let y := t ^ n
    let R := Interp.real.root (env "c" + env "d"*y) 2
    have h := splitFraction (env "a") (env "b") (env "e") (env "f") y R hb0 hA
    norm_num [y, R, mul_inv_rev] at h ⊢
    simp only [mul_comm] at h ⊢
    linear_combination h

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

set_option maxHeartbeats 600000 in
theorem proportional_holds (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rule12_proportional.HoldsIn I := by
  show AntiderivRecHolds I "x" rule12_proportional.conditions rule12_proportional.body rule12_proportional.result rule12_proportional.integrals
  refine antiderivRec_lin1 C _ Toolkit.Statements.merged Toolkit.Statements.multiplier (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule12_proportional])
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rule12_proportional])
  have det := hcs (.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (by simp [rule12_proportional])
  norm_num [Cond.Holds, Defined, eval] at hb hd det
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rule12_proportional, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule12_proportional, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rule12_proportional, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rule12_proportional, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hr] at h0
  have neg := hcs (.gt (.int 0) (.var "p")) (by simp [rule12_proportional])
  have ep := (I.toInt?_eq _ _).mp hp
  have hnP : p < 0 := Toolkit.lt_cast hlt (by simpa [Cond.Holds, Defined, eval, ep] using neg)
  have sum : I.toInt? (env "p" + env "q") = some (p+q) :=
    (I.toInt?_eq _ _).mpr (by rw [ep, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [rule12_proportional, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn, hp, hq, hr, hnP] at h0
  have ha : env "a" + env "b" * t^n ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule12_proportional, Toolkit.Statements.triple, Toolkit.Statements.multiplier, Toolkit.Statements.ratio, Toolkit.Statements.merged, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined,
    Ok, eval, Expr.varList, hn, hp, hq, hr, sum, Toolkit.toInt_neg_one, hb, hd, ha]
  all_goals try solve | grind -ring
  rw [Toolkit.proportionalPower _ _ _ _ _ p q hb det ha, mul_assoc]

theorem rule12_proportional_real : rule12_proportional.Holds .real :=
  proportional_holds Calc.real Interp.real_lt_rat

theorem rule12_proportional_complex : rule12_proportional.Holds .complex :=
  proportional_holds Calc.complex Interp.complex_lt_rat

theorem constantFirst_holds (C : Calc I) : rule12_constant.HoldsIn I := by
  show AntiderivRecHolds I "x" rule12_constant.conditions rule12_constant.body rule12_constant.result rule12_constant.integrals
  refine antiderivRec_lin1 C _ Toolkit.Statements.remaining Toolkit.Statements.binomialMerge_scalar (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rule12_constant])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rule12_constant, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule12_constant, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rule12_constant, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rule12_constant, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hr] at h0
  norm_num [rule12_constant, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn, hp, hq, hr, hb] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule12_constant, Toolkit.Statements.triple, Toolkit.Statements.binomialMerge_scalar, Toolkit.Statements.remaining, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined,
    Ok, eval, Expr.varList, hn, hp, hq, hr, hb, mul_assoc]
  all_goals grind -ring

theorem rule12_constant_real : rule12_constant.Holds .real :=
  constantFirst_holds Calc.real

theorem rule12_constant_complex : rule12_constant.Holds .complex :=
  constantFirst_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 800000 in
theorem rubi1135r30Split_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}
    (C : Calc I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rule11_split.HoldsIn I := by
  show AntiderivRecHolds I "x" rule11_split.conditions rule11_split.body
    rule11_split.result rule11_split.integrals
  refine antiderivRec_lin2 C _ Toolkit.Statements.binomialSplit_rest (.app2 .mul Toolkit.Statements.monomial Toolkit.Statements.binomialSplit_rest) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rule11_split, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rule11_split, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rule11_split, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rule11_split, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hr] at h0
  have eq := (I.toInt?_eq _ _).mp hq
  have pos := hcs (.gt (.var "q") (.int 0)) (by simp [rule11_split])
  have hpos : 0 < q := Toolkit.lt_cast hlt (by simpa [Cond.Holds, Defined, eval, eq] using pos)
  have read : I.toInt? (env "q" + -1) = some (q + -1) := (I.toInt?_eq _ _).mpr (by simp [eq])
  norm_num [rule11_split, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn, hp, hq, hr] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule11_split, Toolkit.Statements.binomialSplit_rest, Toolkit.Statements.triple, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, Ok,
    eval, Expr.varList, hn, hp, hq, hr, read]
  all_goals try solve | grind -ring
  rw [← Toolkit.pred_mul (env "c" + env "d" * t^n) q hpos.ne' (by omega)]
  ring

theorem rule11_split_real : rule11_split.Holds .real :=
  rubi1135r30Split_holds Calc.real Interp.real_lt_rat

theorem rule11_split_complex : rule11_split.Holds .complex :=
  rubi1135r30Split_holds Calc.complex Interp.complex_lt_rat

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

set_option maxHeartbeats 600000 in
theorem transfer {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} (C : Calc I)
    (cs : List Cond) (hs : Cond.ne (.var "b") (.int 0) ∈ cs) :
    AntiderivRecHolds I "x" cs Toolkit.Statements.body (Toolkit.Statements.combine "a" "b" "e" "f") Toolkit.Statements.parts := by
  refine antiderivRec_lin2 C _ (Toolkit.Statements.binomialTransfer_pair (.var "p")) (Toolkit.Statements.binomialTransfer_pair (Toolkit.Statements.increment "p"))
    (Toolkit.Statements.offset "a" "b" "e" "f") (Toolkit.Statements.ratio "b" "f") (by decide) (by decide) ?_
  intro env hcs t hF
  have hb := hcs _ hs
  norm_num [Cond.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [Toolkit.Statements.body, Toolkit.Statements.binomialTransfer_pair, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [Toolkit.Statements.body, Toolkit.Statements.binomialTransfer_pair, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Toolkit.Statements.body, Toolkit.Statements.binomialTransfer_pair, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hq] at h0
  norm_num [Toolkit.Statements.body, Toolkit.Statements.binomialTransfer_pair, Toolkit.Statements.factor, Toolkit.Statements.monomial, Defined, eval, hn, hp, hq] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Toolkit.Statements.body, Toolkit.Statements.binomialTransfer_pair, Toolkit.Statements.factor, Toolkit.Statements.monomial, Toolkit.Statements.offset, Toolkit.Statements.ratio, Toolkit.Statements.increment,
    Defined, Ok, eval, Expr.varList, hn, hp, hq, Toolkit.affineTransfer_readNext hp, Toolkit.toInt_neg_one, hb]
  all_goals try solve | grind -ring
  rw [Toolkit.raisePower _ p (by grind), Toolkit.exchange (env "a") _ (env "e") (env "f") (t^n) hb]
  ring

theorem rule5_transfer_real : rule5_transfer.Holds .real :=
  transfer Calc.real rule5_transfer.conditions (by simp [rule5_transfer])

theorem rule5_transfer_complex : rule5_transfer.Holds .complex :=
  transfer Calc.complex rule5_transfer.conditions (by simp [rule5_transfer])

theorem rule6_transfer_real : rule6_transfer.Holds .real :=
  transfer Calc.real rule6_transfer.conditions (by simp [rule6_transfer])

theorem rule6_transfer_complex : rule6_transfer.Holds .complex :=
  transfer Calc.complex rule6_transfer.conditions (by simp [rule6_transfer])

theorem rule7_transfer_real : rule7_transfer.Holds .real :=
  transfer Calc.real rule7_transfer.conditions (by simp [rule7_transfer])

theorem rule7_transfer_complex : rule7_transfer.Holds .complex :=
  transfer Calc.complex rule7_transfer.conditions (by simp [rule7_transfer])

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule14_real : rule14.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule14,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule14,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule14,Defined,eval,Interp.real,hq] at H
  rcases hr : intValue? (env "r") with _|jr
  · have H := source.self_of_nhds
    normalise [rule14,Defined,eval,Interp.real,hr] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule14])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rule14,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr] at hz
    tauto
  · intro w w0 sourceW
    normalise [rule14,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0] at sourceW
    normalise [rule14,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,hr,w0]
    all_goals aesop

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs
open Filter Topology

theorem zsuccC (x : ℂ) (k : ℤ) (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+1) = x^k*x := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show (k:ℤ)+1 = ((k+1:ℕ):ℤ) by simp, zpow_natCast, zpow_natCast, pow_succ]

theorem readPred (k : ℤ) : Interp.complex.toInt? ((k : ℂ) + -1) = some (k + -1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

theorem readSucc (k : ℤ) : Interp.complex.toInt? ((k : ℂ) + 1) = some (k + 1) :=
  (Interp.complex.toInt?_eq _ _).mpr (by simp)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_5_r6 with non-degeneracy conditions (numerically checked) -/
def rule5_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_5_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.var "b") (.var "e"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "n") (.var "q")) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12160
  description := "RUBI 1.1.3.5 #6"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#6"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs
open Filter Topology

set_option maxHeartbeats 1500000 in
theorem rule5_nondegenerate_complex : rule5_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals
  refine antiderivRec_open Calc.complex _ (explicitPart rule5_nondegenerate.result) (rule5_nondegenerate.integrals.head!.2)
    (coefficient rule5_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  rcases hq : Interp.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hq] at hh
  have eq := (Interp.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rule5_nondegenerate.conditions[1]!) (by simp [rule5_nondegenerate])
  norm_num [rule5_nondegenerate, Cond.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    Toolkit.lt_cast Interp.complex_lt_rat (by simpa using hpositive)
  have guard := hcs (rule5_nondegenerate.conditions[2]!) (by simp [rule5_nondegenerate])
  norm_num [rule5_nondegenerate, Cond.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rule5_nondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule5_nondegenerate, explicitPart, coefficient, Defined, Ok, d, eval, Expr.varList,
    en, ep, eq, Interp.toInt?_cast, readPred, readSucc, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [zsuccC _ p hU, ← Toolkit.pred_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := Toolkit.pred_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

set_option maxHeartbeats 1500000 in
theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result rule6_nondegenerate.integrals
  refine antiderivRec_open Calc.complex _ (explicitPart rule6_nondegenerate.result) (rule6_nondegenerate.integrals.head!.2)
    (coefficient rule6_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  rcases hq : Interp.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hq] at hh
  have eq := (Interp.complex.toInt?_eq _ _).mp hq
  have guard := hcs (rule6_nondegenerate.conditions[1]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rule6_nondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule6_nondegenerate, explicitPart, coefficient, Defined, Ok, d, eval, Expr.varList,
    en, ep, eq, Interp.toInt?_cast, readPred, readSucc, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [zsuccC _ p hU, zsuccC _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := Toolkit.pred_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

set_option maxHeartbeats 1500000 in
theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals
  refine antiderivRec_open Calc.complex _ (explicitPart rule7_nondegenerate.result) (rule7_nondegenerate.integrals.head!.2)
    (coefficient rule7_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.complex.toInt?_eq _ _).mp hn
  rcases hp : Interp.complex.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.complex.toInt?_eq _ _).mp hp
  rcases hq : Interp.complex.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hq] at hh
  have eq := (Interp.complex.toInt?_eq _ _).mp hq
  have hpositive := hcs (rule7_nondegenerate.conditions[0]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, eq] at hpositive
  have hqpos : 0 < q :=
    Toolkit.lt_cast Interp.complex_lt_rat (by simpa using hpositive)
  have guard := hcs (rule7_nondegenerate.conditions[2]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rule7_nondegenerate, Defined, eval, hn, hp, hq] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule7_nondegenerate, explicitPart, coefficient, Defined, Ok, d, eval, Expr.varList,
    en, ep, eq, Interp.toInt?_cast, readPred, readSucc, Toolkit.complex_toInt_neg_one]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [zsuccC _ p hU, ← Toolkit.pred_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := Toolkit.pred_mul t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rule7_nondegenerate.result) (rule7_nondegenerate.integrals.head!.2)
    (coefficient rule7_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hq] at hh
  have eq := (Interp.real.toInt?_eq _ _).mp hq
  have hnPred : Interp.real.toInt? (env "n" + -1) = some (n + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : Interp.real.toInt? (env "n" + 1) = some (n + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : Interp.real.toInt? (env "p" + -1) = some (p + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : Interp.real.toInt? (env "p" + 1) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : Interp.real.toInt? (env "p" + 1 + -1) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : Interp.real.toInt? (env "q" + -1) = some (q + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : Interp.real.toInt? (env "q" + 1) = some (q + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : Interp.real.toInt? (env "q" + 1 + -1) = some q :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have hpositive := hcs (rule7_nondegenerate.conditions[0]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rule7_nondegenerate.conditions[2]!) (by simp [rule7_nondegenerate])
  norm_num [rule7_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rule7_nondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule7_nondegenerate, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq]
  all_goals try solve | grind -ring
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, ← Toolkit.real_zpow_add_neg_one_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  by_cases hnn : n = 0
  · subst n
    norm_num at *
    field_simp [*]
    ring
  · have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
    rw [← hy]
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6_nondegenerate.conditions rule6_nondegenerate.body rule6_nondegenerate.result rule6_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rule6_nondegenerate.result) (rule6_nondegenerate.integrals.head!.2)
    (coefficient rule6_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hq] at hh
  have eq := (Interp.real.toInt?_eq _ _).mp hq
  have hnPred : Interp.real.toInt? (env "n" + -1) = some (n + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : Interp.real.toInt? (env "n" + 1) = some (n + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : Interp.real.toInt? (env "p" + -1) = some (p + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : Interp.real.toInt? (env "p" + 1) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : Interp.real.toInt? (env "p" + 1 + -1) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : Interp.real.toInt? (env "q" + -1) = some (q + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : Interp.real.toInt? (env "q" + 1) = some (q + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : Interp.real.toInt? (env "q" + 1 + -1) = some q :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have guard := hcs (rule6_nondegenerate.conditions[1]!) (by simp [rule6_nondegenerate])
  norm_num [rule6_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rule6_nondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule6_nondegenerate, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  have hV : env "c"+env "d"*t^n ≠ 0 ∨ 0 ≤ q := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, Toolkit.real_zpow_succ_of _ q hV]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^q = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rule5_nondegenerate_real : rule5_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5_nondegenerate.conditions rule5_nondegenerate.body rule5_nondegenerate.result rule5_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rule5_nondegenerate.result) (rule5_nondegenerate.integrals.head!.2)
    (coefficient rule5_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule5_nondegenerate, Defined, eval, hq] at hh
  have eq := (Interp.real.toInt?_eq _ _).mp hq
  have hnPred : Interp.real.toInt? (env "n" + -1) = some (n + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hnSucc : Interp.real.toInt? (env "n" + 1) = some (n + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hpPred : Interp.real.toInt? (env "p" + -1) = some (p + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpSucc : Interp.real.toInt? (env "p" + 1) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; push_cast; ring)
  have hpBack : Interp.real.toInt? (env "p" + 1 + -1) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [ep]; ring)
  have hqPred : Interp.real.toInt? (env "q" + -1) = some (q + -1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqSucc : Interp.real.toInt? (env "q" + 1) = some (q + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; push_cast; ring)
  have hqBack : Interp.real.toInt? (env "q" + 1 + -1) = some q :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [eq]; ring)
  have hpositive := hcs (rule5_nondegenerate.conditions[1]!) (by simp [rule5_nondegenerate])
  norm_num [rule5_nondegenerate, Cond.Holds, Defined, eval, Interp.real, eq] at hpositive
  have hqpos : 0 < q := by exact_mod_cast hpositive
  have guard := hcs (rule5_nondegenerate.conditions[2]!) (by simp [rule5_nondegenerate])
  norm_num [rule5_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at guard
  have h0 := hF.self_of_nhds
  norm_num [rule5_nondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule5_nondegenerate, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
  all_goals try simp only [en, ep, eq, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  have hnn : n ≠ 0 := by assumption
  have ht : n < 0 → t ≠ 0 := by assumption
  have hU : env "a"+env "b"*t^n ≠ 0 ∨ 0 ≤ p := by grind
  rw [Toolkit.real_zpow_succ_of _ p hU, ← Toolkit.real_zpow_add_neg_one_mul (env "c"+env "d"*t^n) q (by omega) (by omega)]
  generalize (env "a" + env "b" * t^n)^p = P
  generalize (env "c" + env "d" * t^n)^(q + -1) = Q
  have hy := Toolkit.real_zpow_add_neg_one_mul t n hnn ht
  rw [← hy]
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `(…)(e + f x^n) = e (…) + f x^n (…)`. -/
theorem integrationRec_splitBinomial_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule10.conditions rule10.body rule10.result
      rule10.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rule10, Defined] at hw ⊢
      exact hw.1
    · filter_upwards [hF] with w hw
      simp only [rule10, Defined] at hw ⊢
      exact ⟨⟨hw.2.2.2, hw.1.1⟩, hw.1.2⟩
  · exact Eventually.of_forall fun _ => by simp [rule10, Defined]
  · simp only [rule10, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (recEnv env (rule10.integrals.map (·.1)) Φ "x" w)
        rule10.result) = fun w => env "e" * Φ "I1" w + env "f" * Φ "I2" w := by
      funext w
      simp [rule10, eval, recEnv]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule10, eval]
    ring

theorem rule10_real : rule10.Holds .real := integrationRec_splitBinomial_holds Interp.real

theorem rule10_complex : rule10.Holds .complex :=
  integrationRec_splitBinomial_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule12_nondegenerate.conditions rule12_nondegenerate.body
    rule12_nondegenerate.result rule12_nondegenerate.integrals
  intro env hc t hF
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkkn] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkkn, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkkn, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkkn, hkkp, hkkq, hkkr] at h
  have hbc' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by rwa [← sub_eq_add_neg]
  have epp1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have eqp1 : intValue? (env "q" + 1) = some (kq + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkq]; push_cast; ring)
  have ho0 : kp + 1 < 0 → kp < 0 := by omega
  have ho1 : kq + 1 < 0 → kq < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule12_nondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kp < 0 → env "a" + env "b" * w ^ kn ≠ 0) ∧
          (kq < 0 → env "c" + env "d" * w ^ kn ≠ 0) ∧ (kr < 0 → env "e" + env "f" * w ^ kn ≠ 0) :=
          by
    intro w h
    simp [rule12_nondegenerate, Defined, eval, Interp.real, hkkn, hkkp, hkkq, hkkr] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.real, hkkn, hkkp, hkkq, hkkr, epp1, eqp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rule12_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, hbc']
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ kn) ^ kp *
        (env "c" + env "d" * t ^ kn) ^ (kq + 1) * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ1 using 1
      simp [eval, Interp.real, hkkn, hkkp, hkkr, eqp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ kn) ^ (kp + 1) *
        (env "c" + env "d" * t ^ kn) ^ kq * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ2 using 1
      simp [eval, Interp.real, hkkn, hkkq, hkkr, epp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule12_nondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * (env "b" * env "c" - env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.real (Function.update env "x" t) rule12_nondegenerate.body =
        (env "a" + env "b" * t ^ kn) ^ kp * (env "c" + env "d" * t ^ kn) ^ kq *
        (env "e" + env "f" * t ^ kn) ^ kr := by
      simp [rule12_nondegenerate, eval, Interp.real, hkkn, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hA0, hC0, -⟩ := hD t hF.self_of_nhds
    have eX0 : (env "c" + env "d" * t ^ kn) ^ (kq + 1) = (env "c" + env "d" * t ^ kn) ^ (kq) *
        (env "c" + env "d" * t ^ kn) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "c" + env "d" *
          t ^ kn) (kq) 1 ((by by_cases hk : kq < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show kq + ((1 : ℕ) : ℤ) = kq + 1 by push_cast; ring] at this
    have eX1 : (env "a" + env "b" * t ^ kn) ^ (kp + 1) = (env "a" + env "b" * t ^ kn) ^ (kp) *
        (env "a" + env "b" * t ^ kn) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" *
          t ^ kn) (kp) 1 ((by by_cases hk : kp < 0; exacts [Or.inl (hA0 hk), Or.inr (by omega)]))
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * t ^ kn) ^ kp = G0
    generalize (env "c" + env "d" * t ^ kn) ^ kq = G1
    generalize (env "e" + env "f" * t ^ kn) ^ kr = G2
    generalize t ^ kn = G3
    field_simp
    ring

theorem rule12_nondegenerate_complex : rule12_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule12_nondegenerate.conditions rule12_nondegenerate.body
    rule12_nondegenerate.result rule12_nondegenerate.integrals
  intro env hc t hF
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule12_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.complex, hkkn] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkp, hkkq, hkkr] at h
  have hbc' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by rwa [← sub_eq_add_neg]
  have epp1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkp]; push_cast; ring)
  have eqp1 : intValue? (env "q" + 1) = some (kq + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkkq]; push_cast; ring)
  have ho0 : kp + 1 < 0 → kp < 0 := by omega
  have ho1 : kq + 1 < 0 → kq < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule12_nondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kp < 0 → env "a" + env "b" * w ^ kn ≠ 0) ∧
          (kq < 0 → env "c" + env "d" * w ^ kn ≠ 0) ∧ (kr < 0 → env "e" + env "f" * w ^ kn ≠ 0) :=
          by
    intro w h
    simp [rule12_nondegenerate, Defined, eval, Interp.complex, hkkn, hkkp, hkkq, hkkr] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, Interp.complex, hkkn, hkkp, hkkq, hkkr, epp1, eqp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rule12_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, hbc']
  · simp only [rule12_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ kn) ^ kp *
        (env "c" + env "d" * t ^ kn) ^ (kq + 1) * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ1 using 1
      simp [eval, Interp.complex, hkkn, hkkp, hkkr, eqp1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ kn) ^ (kp + 1) *
        (env "c" + env "d" * t ^ kn) ^ kq * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ2 using 1
      simp [eval, Interp.complex, hkkn, hkkq, hkkr, epp1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule12_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule12_nondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * (env "b" * env "c" - env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rule12_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval Interp.complex (Function.update env "x" t) rule12_nondegenerate.body =
        (env "a" + env "b" * t ^ kn) ^ kp * (env "c" + env "d" * t ^ kn) ^ kq *
        (env "e" + env "f" * t ^ kn) ^ kr := by
      simp [rule12_nondegenerate, eval, Interp.complex, hkkn, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hA0, hC0, -⟩ := hD t hF.self_of_nhds
    have eX0 : (env "c" + env "d" * t ^ kn) ^ (kq + 1) = (env "c" + env "d" * t ^ kn) ^ (kq) *
        (env "c" + env "d" * t ^ kn) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "c" + env "d" *
          t ^ kn) (kq) 1 ((by by_cases hk : kq < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show kq + ((1 : ℕ) : ℤ) = kq + 1 by push_cast; ring] at this
    have eX1 : (env "a" + env "b" * t ^ kn) ^ (kp + 1) = (env "a" + env "b" * t ^ kn) ^ (kp) *
        (env "a" + env "b" * t ^ kn) ^ 1 := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" *
          t ^ kn) (kp) 1 ((by by_cases hk : kp < 0; exacts [Or.inl (hA0 hk), Or.inr (by omega)]))
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * t ^ kn) ^ kp = G0
    generalize (env "c" + env "d" * t ^ kn) ^ kq = G1
    generalize (env "e" + env "f" * t ^ kn) ^ kr = G2
    generalize t ^ kn = G3
    field_simp
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem binomTripleNegFlip_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule17.conditions rule17.body
      rule17.result rule17.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rule17])
  have hmn : env "mn" = -env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17, Defined, eval, hkn, kmn, hkr] at h
  have hq := Toolkit.eq_intCast_of_toInt hkq
  have knq : I.toInt? (env "n" * env "q") = some (n * q) := T _ _ (by rw [hn, hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule17.body →
      (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rule17, Defined, eval, hkn, kmn, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1 hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have hflip : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0 →
      env "d" + env "c" * w ^ n ≠ 0 := by
    intro w hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  have hpow : ∀ w : 𝕜, (w ≠ 0 ∨ n = 0) → w ^ (n * q) ≠ 0 := by
    intro w hw
    rcases hw with hw | rfl
    · exact zpow_ne_zero _ hw
    · simp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knq, Toolkit.toInt_neg_one]
    have hw' : n < 0 → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwq : n * q < 0 → w ≠ 0 := fun hnq => h0.resolve_right (fun h => by subst h; simp at hnq)
    exact ⟨⟨⟨⟨hw', h2⟩, hw', fun hq0 => hflip w h0 (h4 hq0)⟩, hw', h5⟩, hwq, hpow w h0⟩
  · exact Eventually.of_forall fun _ => by simp [rule17, Defined]
  · simp only [rule17, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule17.integrals.map (·.1)) Φ "x" w)
        rule17.result) = Φ "I1" := by
      funext w
      simp [rule17, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨h0, -, -, -⟩ := hD t hF.self_of_nhds
    simp [rule17, eval, hkn, hkp, hkq, hkr, kmn, knq, Toolkit.toInt_neg_one]
    rw [show env "c" + env "d" * (t ^ n)⁻¹ = env "c" + env "d" * t ^ (-n) by rw [zpow_neg],
      Toolkit.neg_flip t (env "c") (env "d") n q h0]
    ring

theorem rule17_real : rule17.Holds .real :=
  binomTripleNegFlip_holds Interp.real

theorem rule17_complex : rule17.Holds .complex :=
  binomTripleNegFlip_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem binomTriplePosFlip_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule18.conditions rule18.body
      rule18.result rule18.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")))
    (by simp [rule18])
  have hmn : env "mn" = -env "n" := by simpa [Cond.Holds, Defined, eval] using heq.2.2
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18, Defined, eval, hkn] at h
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have kmn : I.toInt? (env "mn") = some (-n) := T _ _ (by rw [hmn, hn]; push_cast; ring)
  have kmn' : I.toInt? (-env "n") = some (-n) := T _ _ (by rw [hn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18, Defined, eval, hkn, kmn, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18, Defined, eval, hkn, kmn, hkq] at h
  rcases hkr : I.toInt? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rule18, Defined, eval, hkn, kmn, hkr] at h
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hr := Toolkit.eq_intCast_of_toInt hkr
  have knpr : I.toInt? (env "n" * (env "p" + env "r")) = some (n * (p + r)) :=
    T _ _ (by rw [hn, hp, hr]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule18.body →
      (w ≠ 0 ∨ n = 0) ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
        (q < 0 → env "c" + env "d" * (w ^ n)⁻¹ ≠ 0) ∧ (r < 0 → env "e" + env "f" * w ^ n ≠ 0) := by
    intro w h
    simp [rule18, Defined, eval, hkn, kmn, hkp, hkq, hkr] at h
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -, h5⟩ := h
    refine ⟨?_, h2, h4, h5⟩
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · exact Or.inl (h1 hn0)
    · exact Or.inr hn0
    · exact Or.inl (h3 hn0)
  have bflip : ∀ w a b : 𝕜, (w ≠ 0 ∨ n = 0) → a + b * w ^ n ≠ 0 → b + a * (w ^ n)⁻¹ ≠ 0 := by
    intro w a b hw h0 h1
    apply h0
    rcases hw with hw | rfl
    · have hn' : w ^ n ≠ 0 := zpow_ne_zero n hw
      field_simp at h1
      linear_combination h1
    · simp at h1 ⊢; linear_combination h1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0, h2, h4, h5⟩ := hD w hw
    simp [Defined, eval, hkn, hkp, hkq, hkr, knpr, kmn', Toolkit.toInt_neg_one]
    have hw'' : 0 < n → w ≠ 0 := fun hn0 => h0.resolve_right (by omega)
    have hwp : n * (p + r) < 0 → w ≠ 0 := fun h => h0.resolve_right (fun hn => by subst hn; simp at h)
    exact ⟨⟨⟨hwp, hw'', fun hp0 => bflip w _ _ h0 (h2 hp0)⟩, hw'', h4⟩, hw'',
      fun hr0 => bflip w _ _ h0 (h5 hr0)⟩
  · exact Eventually.of_forall fun _ => by simp [rule18, Defined]
  · simp only [rule18, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (recEnv env (rule18.integrals.map (·.1)) Φ "x" w)
        rule18.result) = Φ "I1" := by
      funext w
      simp [rule18, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rule18, eval, hkn, hkp, hkq, hkr, kmn, kmn', knpr, Toolkit.toInt_neg_one]
    obtain ⟨h0, -, -, -⟩ := hD t hF.self_of_nhds
    rw [Toolkit.pos_flip t (env "a") (env "b") n p h0, Toolkit.pos_flip t (env "e") (env "f") n r h0]
    simp only [zpow_neg]
    rcases h0 with ht | rfl
    · rw [mul_add, zpow_add₀ ht]; ring
    · simp

theorem rule18_real : rule18.Holds .real :=
  binomTriplePosFlip_holds Interp.real

theorem rule18_complex : rule18.Holds .complex :=
  binomTriplePosFlip_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.5 #30** with `b ≠ 0`, `p < 0` and `q > 0`: `d (a + b xⁿ) + (b c - a d) = b (c + d xⁿ)`. -/
theorem integrationRec60_rubi1135r30Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule11_nondegenerate.conditions rule11_nondegenerate.body rule11_nondegenerate.result rule11_nondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rule11_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_p := hc (.gt (.int 0) (.var "p")) (by simp [rule11_nondegenerate])
  have hg_q := hc (.gt (.var "q") (.int 0)) (by simp [rule11_nondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule11_nondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rule11_nondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule11_nondegenerate, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rule11_nondegenerate, Defined, eval, hk_n, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hi0 : i < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_p
    rw [h_p] at hg_p
    have h' : I.lt ((i : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : 0 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "p" + 1) = some (i + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "q" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2' : I.toInt? (env "q" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule11_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (i < 0 → (env "a" + env "b" * w ^ j) ≠ 0) ∧ (k < 0 → (env "c" + env "d" * w ^ j) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule11_nondegenerate, Defined, eval, hk_n, hk_p, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      obtain ⟨hj, hi, hk, hl⟩ := hw'
      exact ⟨⟨⟨hj, fun h => hi (by omega)⟩, hj, fun h => absurd h (by omega)⟩, hj, hl⟩
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      obtain ⟨hj, hi, hk, hl⟩ := hw'
      exact ⟨⟨⟨hj, fun h => hi (by omega)⟩, hj, fun h => absurd h (by omega)⟩, hj, hl⟩
  · exact Eventually.of_forall fun w => by
      simp [rule11_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      exact hb0
  · simp only [rule11_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ (i + 1) * (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "e" + env "f" * t ^ j) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ j) ^ i * (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "e" + env "f" * t ^ j) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rule11_nondegenerate.body = (env "a" + env "b" * t ^ j) ^ i * (env "c" + env "d" * t ^ j) ^ k * (env "e" + env "f" * t ^ j) ^ l := by
      simp [rule11_nondegenerate, eval, hk_n, hk_p, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (recEnv env (rule11_nondegenerate.integrals.map (·.1)) Φ "x" w) rule11_nondegenerate.result) =
        fun w => env "d" * (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" + -1 * env "a" * env "d") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule11_nondegenerate, eval, recEnv, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hX : (env "a" + env "b" * t ^ j) ^ (i + 1) = (env "a" + env "b" * t ^ j) ^ i * (env "a" + env "b" * t ^ j) := Toolkit.zpow_add_one_of _ _ (Or.inl (ht.2.1 (by omega)))
    have hZ : (env "c" + env "d" * t ^ j) ^ k = (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "c" + env "d" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hX, hZ]
    have hb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "a" + env "b" * t ^ j) ^ i = X
    generalize (env "c" + env "d" * t ^ j) ^ (k - 1) = Z
    generalize (env "e" + env "f" * t ^ j) ^ l = Y
    generalize (env "b")⁻¹ = bi at hb ⊢
    linear_combination (X * Z * Y * (env "c" + env "d" * t ^ j)) * hb

theorem rule11_nondegenerate_real : rule11_nondegenerate.Holds .real :=
  integrationRec60_rubi1135r30Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule11_nondegenerate_complex : rule11_nondegenerate.Holds .complex :=
  integrationRec60_rubi1135r30Nondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b x^n)^p (e + f x^n)/(c + d x^n), split, when d ≠ 0 -/
def rule9_powerRatioSplitNondegenerate : CRule where
  id := "integration.power_ratio_split_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")), ("I2", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 9102
  description := "∫ (a + b x^n)^p (e + f x^n)/(c + d x^n), split, when d ≠ 0"
  provenance := S1.Helpers.integrationRec92_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#10"

/-- Partial fractions of (e + f x^n)/((a + b x^n) (c + d x^n)), when b c - a d ≠ 0 -/
def rule2_partialFractionsGeneralNondegenerate : CRule where
  id := "integration.partial_fractions_general_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))), ("I2", .app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 9103
  description := "Partial fractions of (e + f x^n)/((a + b x^n) (c + d x^n)), when b c - a d ≠ 0"
  provenance := S1.Helpers.integrationRec92_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:2" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem powerRatioNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule9_powerRatioSplitNondegenerate.conditions rule9_powerRatioSplitNondegenerate.body rule9_powerRatioSplitNondegenerate.result rule9_powerRatioSplitNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "d") (.int 0)) (by simp [rule9_powerRatioSplitNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_powerRatioSplitNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule9_powerRatioSplitNondegenerate, Defined, eval, hk_n, hk_p] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule9_powerRatioSplitNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule9_powerRatioSplitNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rule9_powerRatioSplitNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, hN0] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rule9_powerRatioSplitNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule9_powerRatioSplitNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule9_powerRatioSplitNondegenerate.integrals.map (·.1)) Φ "x" w) rule9_powerRatioSplitNondegenerate.result) =
        fun w => (((env "f" * (env "d")⁻¹) * Φ "I1" w) + ((((env "d" * env "e") + (((-1) * env "c") * env "f")) * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule9_powerRatioSplitNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule9_powerRatioSplitNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p]
    first | (field_simp; ring) | (trace_state; sorry)

theorem pfGeneralNondeg_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule2_partialFractionsGeneralNondegenerate.conditions rule2_partialFractionsGeneralNondegenerate.body rule2_partialFractionsGeneralNondegenerate.result rule2_partialFractionsGeneralNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule2_partialFractionsGeneralNondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_partialFractionsGeneralNondegenerate, Defined, eval, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_partialFractionsGeneralNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule2_partialFractionsGeneralNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rule2_partialFractionsGeneralNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hN0] at hw ⊢
    first | done | exact hw | tauto | (trace_state; sorry)
  · simp only [rule2_partialFractionsGeneralNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule2_partialFractionsGeneralNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule2_partialFractionsGeneralNondegenerate.integrals.map (·.1)) Φ "x" w) rule2_partialFractionsGeneralNondegenerate.result) =
        fun w => (((((env "b" * env "e") + (((-1) * env "a") * env "f")) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))⁻¹) * Φ "I1" w) + ((((-1) * ((env "d" * env "e") + (((-1) * env "c") * env "f"))) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule2_partialFractionsGeneralNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule2_partialFractionsGeneralNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n]
    first | (field_simp; ring) | (trace_state; sorry)

theorem rule9_powerRatioSplitNondegenerate_real : rule9_powerRatioSplitNondegenerate.Holds .real := powerRatioNondeg_holds Interp.real

theorem rule9_powerRatioSplitNondegenerate_complex : rule9_powerRatioSplitNondegenerate.Holds .complex := powerRatioNondeg_holds Interp.complex

theorem rule2_partialFractionsGeneralNondegenerate_real : rule2_partialFractionsGeneralNondegenerate.Holds .real := pfGeneralNondeg_holds Interp.real

theorem rule2_partialFractionsGeneralNondegenerate_complex : rule2_partialFractionsGeneralNondegenerate.Holds .complex := pfGeneralNondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.5 #1: rewriting as the same integral. -/
theorem rubi1135r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi1135r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi1135r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 1.1.3.5 #39: rewriting as the same integral. -/
theorem rubi1135r39_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body rule15.result
      rule15.integrals := by
  intro env _ t hF
  simp [rule15, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi1135r39_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi1135r39_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor _root_.OSR.Toolkit.Statements.triple
  _root_.OSR.Toolkit.Statements.binomialSplit_rest _root_.OSR.Toolkit.Statements.binomialTransfer_pair _root_.OSR.Toolkit.Statements.body _root_.OSR.Toolkit.Statements.parts
  _root_.OSR.Toolkit.Statements.multiplier _root_.OSR.Toolkit.Statements.merged _root_.OSR.Toolkit.Statements.remaining _root_.OSR.Toolkit.Statements.binomialMerge_scalar
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #3: `e + f x^n = f / b (a + b x^n) + (e - a f / b)`. -/
theorem rubi1135r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hR⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ I.root (c + d * P.pow x n) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => by simpa using K.ne_zero _ _ h
  obtain ⟨hA0, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hN, hR⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hN, hR⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (f * b⁻¹)).add (h2.const_mul ((b * e + -(a * f)) * b⁻¹)) using 1
  generalize I.root (c + d * P.pow t n) 2 = R at hR0 ⊢
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi1135r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi1135r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #6: raising the exponent of `a + b x^n`. -/
theorem rubi1135r6Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5_nondegenerate.conditions
      rule5_nondegenerate.body
      rule5_nondegenerate.result rule5_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule5_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, ⟨⟨ha, hb⟩, hn0⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hC.self_of_nhds)).const_mul
    ((a * f + -(b * e)) * (a * b * n * (p + 1))⁻¹)).add (h1.const_mul ((a * b * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq (-1) hC0
    (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * P.pow t n) p = U, P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rule5_nondegenerate_fractional_real : rule5_nondegenerate.HoldsF .real :=
  rubi1135r6Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_nondegenerate_fractional_complex : rule5_nondegenerate.HoldsF .complex :=
  rubi1135r6Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #30: one factor `c + d x^n` is distributed. -/
theorem rubi1135r30Split_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule11_split.conditions
      rule11_split.body
      rule11_split.result rule11_split.integrals := by
  intro env _ t hF
  simp [rule11_split, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (c)).add (h2.const_mul (d)) using 1
  rw [K.pow_eq (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * P.pow t n) q = U
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rule11_split_fractional_real : rule11_split.HoldsF .real :=
  rubi1135r30Split_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule11_split_fractional_complex : rule11_split.HoldsF .complex :=
  rubi1135r30Split_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #6: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi1135r6Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule5_transfer.conditions
      rule5_transfer.body
      rule5_transfer.result rule5_transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule5_transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [rule5_transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rule5_transfer_fractional_real : rule5_transfer.HoldsF .real :=
  rubi1135r6Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule5_transfer_fractional_complex : rule5_transfer.HoldsF .complex :=
  rubi1135r6Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #7: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi1135r7Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule6_transfer.conditions
      rule6_transfer.body
      rule6_transfer.result rule6_transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule6_transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [rule6_transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rule6_transfer_fractional_real : rule6_transfer.HoldsF .real :=
  rubi1135r7Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule6_transfer_fractional_complex : rule6_transfer.HoldsF .complex :=
  rubi1135r7Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #8: `e + f x^n = (e - a f / b) + (f / b) (a + b x^n)`. -/
theorem rubi1135r8Transfer_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule7_transfer.conditions
      rule7_transfer.body
      rule7_transfer.result rule7_transfer.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rule7_transfer])
  simp [CondF, DefinedF, evalF] at hb
  simp [rule7_transfer, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (e - a * (f * b⁻¹))).add (h2.const_mul (f * b⁻¹)) using 1
  rw [K.pow_eq (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rule7_transfer_fractional_real : rule7_transfer.HoldsF .real :=
  rubi1135r8Transfer_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_transfer_fractional_complex : rule7_transfer.HoldsF .complex :=
  rubi1135r8Transfer_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #31 with `b = 0`: the constant factor `a^p`. -/
theorem constantFirst_holdsF (I : Interp 𝕜) (P : PowerExt I) :
    AntiderivRecHoldsF I P "x" rule12_constant.conditions
      rule12_constant.body
      rule12_constant.result rule12_constant.integrals := by
  intro env hcs t hF
  simp [rule12_constant, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  refine ⟨by tauto, fun Φ h1 => ⟨hA.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow a p) using 1
  ring

theorem rule12_constant_fractional_real : rule12_constant.HoldsF .real :=
  constantFirst_holdsF Interp.real PowerExt.real

theorem rule12_constant_fractional_complex : rule12_constant.HoldsF .complex :=
  constantFirst_holdsF Interp.complex PowerExt.complex

omit [CharZero 𝕜] in
/-- Release #14: the substitution `u = 1 / x`. -/
theorem r1135c14_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule14.conditions rule14.body
      rule14.result rule14.integrals rule14.substs := by
  intro env hcs t hF
  simp [rule14, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q, env "r" = r, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have near {a b p : 𝕜} (h : P.powDefined (a + b * t ^ N) p) :
      ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N)) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using h))
  have hA' := near hA.self_of_nhds
  have hC' := near hC.self_of_nhds
  have hE' := near hE.self_of_nhds
  have i1 := K.int_defined_nhds hi (-N)
  push_cast at i1
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rule14_fractional_real : rule14.HoldsF .real :=
  r1135c14_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule14_fractional_complex : rule14.HoldsF .complex :=
  r1135c14_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #31 with proportional factors: at `a = b = -1`, `c = d = e = 1`, `f = 0`, `n = 1`, `r = 1`,
`p = -1`, `q = -3/2` and `x = 1` the integrand is defined, but the integral contains
`(-1 - x)^(-5/2)`. -/
theorem rule12_proportional_fractional_counterexample_real : ¬rule12_proportional.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rule12_proportional.conditions, CondF Interp.real PowerExt.real env c :=
    by
    simp [rule12_proportional, CondF, DefinedF, evalF, env, PowerExt.real, Interp.real]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedF Interp.real PowerExt.real (Function.update env "x" v)
      rule12_proportional.body := by
    simp [rule12_proportional, DefinedF, evalF, env, PowerExt.real, Interp.real,
      Function.update]
    have hp : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨⟨hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inr ⟨by linarith, -1, by norm_num⟩⟩,
      hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inl (by linarith)⟩,
      hp.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule12_proportional, DefinedF, evalF, env, PowerExt.real, Interp.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule12_proportional_fractional_counterexample_complex : ¬rule12_proportional.HoldsF .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rule12_proportional.conditions, CondF Interp.complex PowerExt.complex env
    c := by
    simp [rule12_proportional, CondF, DefinedF, evalF, env, PowerExt.complex, Interp.complex]
    exact ⟨⟨-1, (intValue?_eq _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedF Interp.complex PowerExt.complex (Function.update env "x" v)
      rule12_proportional.body := by
    simp [rule12_proportional, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
      Function.update]
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + x ∈ Complex.slitPlane :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨⟨h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inr
      ⟨fun h0 => Complex.slitPlane_ne_zero h (by linear_combination -h0), -1, by norm_num⟩⟩,
      h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inl h⟩, h1.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule12_proportional, DefinedF, evalF, env, PowerExt.complex, Interp.complex,
    Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule16_fractional_real : CRule.HoldsF rule16 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rule16_fractional_complex : CRule.HoldsF rule16 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_3_5

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_5.rule9_powerRatioSplit_complex : OSR.Rubi.S1_1_3_5.rule9_powerRatioSplit.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_5.rule9_powerRatioSplitNondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule9_powerRatioSplit, OSR.Rubi.S1_1_3_5.rule9_powerRatioSplitNondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule9_powerRatioSplitNondegenerate_complex

theorem OSR.Rubi.S1_1_3_5.rule9_powerRatioSplit_real : OSR.Rubi.S1_1_3_5.rule9_powerRatioSplit.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_5.rule9_powerRatioSplitNondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule9_powerRatioSplit, OSR.Rubi.S1_1_3_5.rule9_powerRatioSplitNondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule9_powerRatioSplitNondegenerate_real

theorem OSR.Rubi.S1_1_3_5.rule3_fractional_complex : OSR.Rubi.S1_1_3_5.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_5.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule3, OSR.Rubi.S1_1_3_5.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_5.rule3_fractional_real : OSR.Rubi.S1_1_3_5.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_5.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule3, OSR.Rubi.S1_1_3_5.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_5.rule3_real : OSR.Rubi.S1_1_3_5.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_5.rule3_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule3, OSR.Rubi.S1_1_3_5.rule3_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule3_nondegenerate_real

theorem OSR.Rubi.S1_1_3_5.rule11_complex : OSR.Rubi.S1_1_3_5.rule11.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_5.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule11, OSR.Rubi.S1_1_3_5.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule11_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_5.rule11_fractional_complex : OSR.Rubi.S1_1_3_5.rule11.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_5.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule11, OSR.Rubi.S1_1_3_5.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule11_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_5.rule11_fractional_real : OSR.Rubi.S1_1_3_5.rule11.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_5.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule11, OSR.Rubi.S1_1_3_5.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule11_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_5.rule11_real : OSR.Rubi.S1_1_3_5.rule11.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_5.rule11_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_5.rule11, OSR.Rubi.S1_1_3_5.rule11_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_5.rule11_nondegenerate_real

theorem OSR.Rubi.S1_1_3_5.rule5_complex : OSR.Rubi.S1_1_3_5.rule5.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_5.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule5, OSR.Rubi.S1_1_3_5.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_5.rule5_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_5.rule5_fractional_complex : OSR.Rubi.S1_1_3_5.rule5.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_5.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule5, OSR.Rubi.S1_1_3_5.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_5.rule5_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_5.rule5_fractional_real : OSR.Rubi.S1_1_3_5.rule5.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_5.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule5, OSR.Rubi.S1_1_3_5.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_5.rule5_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_5.rule5_real : OSR.Rubi.S1_1_3_5.rule5.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_5.rule5_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule5, OSR.Rubi.S1_1_3_5.rule5_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h1 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule5])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_5.rule5_nondegenerate_real

theorem OSR.Rubi.S1_1_3_5.rule7_complex : OSR.Rubi.S1_1_3_5.rule7.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_5.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule7, OSR.Rubi.S1_1_3_5.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_5.rule7_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_5.rule7_fractional_complex : OSR.Rubi.S1_1_3_5.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_5.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule7, OSR.Rubi.S1_1_3_5.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_5.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_5.rule7_fractional_real : OSR.Rubi.S1_1_3_5.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_5.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule7, OSR.Rubi.S1_1_3_5.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_5.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_5.rule7_real : OSR.Rubi.S1_1_3_5.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_5.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_5.rule7, OSR.Rubi.S1_1_3_5.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "q") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_5.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_5.rule7_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_5

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule4_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨-, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hn1 : I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * P.pow x n) 2 * h)
  refine ⟨⟨⟨⟨H8, H10⟩, ⟨H8, H12⟩, hn1⟩, ⟨⟨H8, H10⟩, H8, H12⟩, H13⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : I.root (a + b
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (c + d * P.pow x n) 2 * h)
  have hs1 := L.root_sq _ H10
  generalize P.pow x n = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(X1 * b) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_linear Laws.real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule17_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨rfl, k1, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (k1 : 𝕜)) (r := P.pow x n ^ k1) k1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H4 ⊢
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : P.pow x n * c + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d) * (1 / P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp), h, zero_mul])
  have hz1 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := c + d * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * c + d) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (by
      rw [show c + d * (P.pow x n)⁻¹ = (P.pow x n * c + d) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : d + c * P.pow x n ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp4 := L.int_pow (v := d + c * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * c + d) ^ k1) k1
      (hn2)
      (by ring) (by
      rw [show d + c * P.pow x n = (P.pow x n * c + d) by ring, ])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H1, H2⟩, H1, hp4.1⟩, H1, H6⟩, hp2.1, (zpow_ne_zero k1 (L.pow_ne H1))⟩, ?_⟩
  ring

theorem rule17_fractional_real : rule17.HoldsF .real := rule17_reduction Laws.real

theorem rule17_fractional_complex : rule17.HoldsF .complex := rule17_reduction Laws.complex

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨rfl, ⟨k1, rfl⟩, k2, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (k1 + k2) = P.pow x n ^ k1 * P.pow x n ^ k2 := zpow_shift₂ (m := k1) (n :=
      k2) (L.pow_ne H1) 1 1 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * ((k1 : 𝕜) + (k2 : 𝕜))) (r :=
      P.pow x n ^ k1 * P.pow x n ^ k2) (k1 + k2) 0 H1 rfl
      (by push_cast; ring) (by rw [hz1] <;> simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H4 ⊢
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination h)
  have hp3 := L.int_pow (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H2)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hn2 : P.pow x n * f + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination h)
  have hp4 := L.int_pow (v := e + f * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n * f + e) ^ k2) k2
      (L.pow.ne_zero _ _ H6)
      (by ring) (by
      rw [show e + f * P.pow x n = (P.pow x n * f + e) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn3 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n * b + a)) / (P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H1))
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.int_pow (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hn4 : f + e * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show f + e * (P.pow x n)⁻¹ = ((P.pow x n * f + e)) / (P.pow x n) by
        (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) ((L.pow_ne H1))
  have hz3 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow_ne H1) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.int_pow (v := f + e * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r :=
      (P.pow x n * f + e) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn4)
      (by ring) (by
      rw [show f + e * (P.pow x n)⁻¹ = (P.pow x n * f + e) * P.pow x n ^ (-1 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-1 : ℤ) * k2 = -k2 by ring, hz3])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H4⟩, hp1.1, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H1))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H1))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize X1 ^ k2 = X3 at *
  generalize P.pow (c + d * X1⁻¹) q = X4 at *
  generalize (X1 * b + a) ^ k1 = X5 at *
  generalize (X1 * f + e) ^ k2 = X6 at *
  field_simp

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_reduction Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_5
