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
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3_2.Lemmas
public import OSR.Rubi.C1.S1_1_3_2.Proofs5
public import OSR.Rubi.C1.S1_1_3_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.WeakerConditions
public import OSR.TrinomialPrimitive

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.2 #3 when b n (p + 1) ≠ 0 -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r3_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7050
  description := "RUBI 1.1.3.2 #3 when b n (p + 1) ≠ 0"
  provenance := S1_1.Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#3"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_2_r3_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem direct_rubi1132r3Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivHoldsUnderF I P "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
      rule3_nondegenerate.result := by
  intro env hcs t hF
  simp [rule3_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain ⟨-, hFn, hFA⟩ := hF
  refine ⟨⟨⟨hFn, hFA.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨⟨hb, hn⟩, hp⟩⟩, ?_⟩
  convert (K.hasDerivAt_binomial1 hFn.self_of_nhds (K.defined_add_one hFA.self_of_nhds)).mul_const
    (P.pow (b * n * (p + 1)) (-1)) using 1
  simp only [add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_neg_one]
  generalize P.pow (a + b * P.pow t n) p = X at *
  generalize P.pow t (n - 1) = T at *
  field_simp

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  direct_rubi1132r3Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  direct_rubi1132r3Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.3.2 #6 when a c (m + 1) ≠ 0 -/
def rule6_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r6_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:6"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 7070
  description := "RUBI 1.1.3.2 #6 when a c (m + 1) ≠ 0"
  provenance := S1_1.Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:6" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#6"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi_1_1_3_2_r6_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem direct_rubi1132r6Nondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivHoldsUnderF I P "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result := by
  intro env hcs t hF
  simp [rule6_nondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hn, hs⟩, -, ⟨ha, hc⟩, hm⟩ := hcs
  have hn0 := K.ne_of_closed_neg_one hn
  rw [K.pow_neg_one] at hs
  obtain ⟨hFc, hFn, hFA⟩ := hF
  have ht := K.ne_zero _ _ hFn.self_of_nhds
  have hC := K.ne_zero _ _ hFc.self_of_nhds
  have hA := K.ne_zero _ _ hFA.self_of_nhds
  refine ⟨⟨⟨hFc.mono fun v hv => K.defined_add_one hv, hFn, hFA.mono fun v hv => K.defined_add_one hv⟩,
    Or.inl ⟨⟨ha, hc⟩, hm⟩⟩, ?_⟩
  convert (((K.hasDerivAt_scale1 (K.defined_add_one hFc.self_of_nhds)).mul
    (K.hasDerivAt_binomial1 hFn.self_of_nhds (K.defined_add_one hFA.self_of_nhds))).mul_const
    (P.pow (a * c * (m + 1)) (-1))) using 1
  simp only [add_sub_cancel_right]
  rw [K.pow_neg_one, K.pow_add_one p hA, K.pow_add_one m hC]
  rw [show P.pow t n = P.pow t (n - 1) * t by rw [← K.pow_add_one _ ht]; ring_nf]
  have hs' : m + 1 + n * (p + 1) = 0 := by
    field_simp at hs; linear_combination hs
  generalize P.pow (c * t) m = X at *
  generalize P.pow (a + b * P.pow t n) p = Y at *
  generalize P.pow t (n - 1) = T at *
  obtain rfl : m = -1 - n * (p + 1) := by linear_combination hs'
  field_simp
  ring

theorem rule6_nondegenerate_fractional_real : rule6_nondegenerate.HoldsF .real :=
  direct_rubi1132r6Nondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem rule6_nondegenerate_fractional_complex : rule6_nondegenerate.HoldsF .complex :=
  direct_rubi1132r6Nondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1132c1_proof (I : Interp K) : AntiderivRecHolds I "x"
    rule1.conditions rule1.body rule1.result rule1.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "a2"*env "b1")+(env "a1"*env "b2"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0))) (by simp [rule1])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule1,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule1,Defined,eval,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule1,Defined,eval,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2n : I.toInt? (2*env "n")=some (2*jn) := (I.toInt?_eq _ _).2 (by rw [vn];push_cast;ring)
  have sgn : 2*jn<0 ↔ jn<0 := by omega
  have square (z:K) : z^(2*jn) = (z^jn)^2 := by rw [mul_comm,zpow_mul];norm_num
  have factor (z:K) : ((env "a1"*env "a2")+(env "b1"*env "b2"*(z^(2*jn))))=(env "a1"+(env "b1"*(z^jn)))*(env "a2"+(env "b2"*(z^jn))) := by
    rw [square]
    linear_combination -(z^jn)*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rule1,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,square] at hz
    normalise [rule1,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rule1,Defined,eval,hm,hn,hp,i2,i3,i4,h2n,sgn,factor,mul_zpow]
    ring

theorem rule1_real : rule1.Holds .real := r1132c1_proof Interp.real

theorem rule1_complex : rule1.Holds .complex := r1132c1_proof Interp.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

def rule4_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r4_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 3070
  description := "RUBI 1.1.3.2 #4"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:4" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#4"

def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_2_r7_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 3090
  description := "RUBI 1.1.3.2 #7"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:7" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus Filter Topology

/-- The cross term vanishes under the converted equality condition. -/
theorem binomial_product_derivative_factor {K : Type} [CommRing K]
    (a1 a2 b1 b2 t : K) (h : a2 * b1 + a1 * b2 = 0) :
    b1 * (a2 + b2 * t) + b2 * (a1 + b1 * t) = 2 * b1 * b2 * t := by
  linear_combination h

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- RUBI 1.1.3.2 #4 with nonzero denominator. -/
theorem rubi1132r4Nondeg_holds (I : Interp K) :
    AntiderivHoldsUnder I "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hc t hF
  have hd : 2 * env "b1" * env "b2" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2)
      (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))
      (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmn : env "m" = 2 * env "n" - 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n"))
      (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, sub_eq_add_neg] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkm : I.toInt? (env "m") = some (2 * n - 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmn, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule4_nondegenerate.body →
      (2 * n - 1 < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a1" + env "b1" * w ^ n ≠ 0) ∧
      (p < 0 → env "a2" + env "b2" * w ^ n ≠ 0) := by
    intro w h
    simp [rule4_nondegenerate, Defined, eval, hkm, hkn, hkp] at h
    exact ⟨fun hm => h.1.1 (by omega), h.1.2.1, h.1.2.2, h.2.2⟩
  have hDG : ∀ w, Defined I (Function.update env "x" w) rule4_nondegenerate.body →
      Defined I (Function.update env "x" w) rule4_nondegenerate.result := by
    intro w hw
    obtain ⟨hm, hx, hu, hv⟩ := hD w hw
    simp [rule4_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hd]
    exact ⟨⟨hx, fun h => hu (by omega)⟩, ⟨hx, fun h => hv (by omega)⟩⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · have hE : ∀ w, eval I (Function.update env "x" w) rule4_nondegenerate.result =
        (env "a1" + env "b1" * w ^ n) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ n) ^ (p + 1) *
        (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rule4_nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule4_nondegenerate.body =
        t ^ (2 * n - 1) * (env "a1" + env "b1" * t ^ n) ^ p *
        (env "a2" + env "b2" * t ^ n) ^ p := by
      simp [rule4_nondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule4_nondegenerate.result) =
      fun w => (env "a1" + env "b1" * w ^ n) ^ (p + 1) *
        (env "a2" + env "b2" * w ^ n) ^ (p + 1) *
        (2 * env "b1" * env "b2" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have hu0 : env "a1" + env "b1" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv0 : env "a2" + env "b2" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b1")).const_add (env "a1")
    have hV := ((hasDerivAt_zpow n t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu) hU).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv) hV)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def]
    have zsucc (A : K) (j : ℤ) (h : A ≠ 0 ∨ 0 ≤ j) : A ^ (j + 1) = A ^ j * A := by
      rcases h with h | h
      · exact zpow_add_one₀ h j
      · lift j to ℕ using h
        rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, zpow_natCast, pow_succ]
    rw [zsucc _ _ hu0, zsucc _ _ hv0]
    have hpow : t ^ (n - 1) * t ^ n = t ^ (2 * n - 1) := by
      by_cases hz : t = 0
      · have hnpos : 0 < n := by
          by_contra h
          exact ht.1 (by omega) hz
        rw [hz, zero_zpow n (by omega), mul_zero, zero_zpow (2 * n - 1) (by omega)]
      · rw [← zpow_add₀ hz]
        congr 1
        omega
    rw [hn, hp] at hd ⊢
    push_cast at hd ⊢
    simp only [add_sub_cancel_right]
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      ((p : K) + 1) * (n : K) * (env "a1" + env "b1" * t ^ n) ^ p *
        (env "a2" + env "b2" * t ^ n) ^ p * t ^ (n - 1) * hcross +
      (2 * env "b1" * env "b2" * (n : K) * ((p : K) + 1) *
        (env "a1" + env "b1" * t ^ n) ^ p * (env "a2" + env "b2" * t ^ n) ^ p) * hpow

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real :=
  rubi1132r4Nondeg_holds Interp.real

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex :=
  rubi1132r4Nondeg_holds Interp.complex

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus Filter Topology

/-- The coefficient identity needed after differentiating the product. -/
theorem binomial_product_coefficient {K : Type} [CommRing K]
    (a1 a2 b1 b2 x m n p : K)
    (hcross : a2 * b1 + a1 * b2 = 0)
    (hexp : m + 1 + 2 * n * (p + 1) = 0) :
    (m + 1) * (a1 + b1 * x) * (a2 + b2 * x) +
      n * (p + 1) * x *
        (b1 * (a2 + b2 * x) + b2 * (a1 + b1 * x)) =
      (m + 1) * a1 * a2 := by
  linear_combination ((m + 1) * x + n * (p + 1) * x) * hcross +
    b1 * b2 * x ^ 2 * hexp

end

section
open OSR.IntegrationNum1
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- RUBI 1.1.3.2 #7 with its denominator required to be nonzero. -/
theorem rubi1132r7Nondeg_holds (I : Interp K) :
    AntiderivHoldsUnder I "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
      rule7_nondegenerate.result := by
  intro env hc t hF
  have hd : env "a1" * env "a2" * env "c" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2"))
      (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rule7_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1))
    (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0))
    (by simp [rule7_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_neg_one] at heq
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : K) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj0 : (j : K) ≠ 0 := by
    intro h
    apply heq.1
    rw [hn, h]
  have hqj : (k : K) + 1 + 2 * j * ((q : K) + 1) = 0 := by
    have h := heq.2
    rw [hm, hn, hp] at h
    field_simp at h
    linear_combination h
  have hD : ∀ w, Defined I (Function.update env "x" w) rule7_nondegenerate.body →
      (k < 0 → env "c" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧
      (q < 0 → env "a1" + env "b1" * w ^ j ≠ 0) ∧
      (q < 0 → env "a2" + env "b2" * w ^ j ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have hDG : ∀ w, Defined I (Function.update env "x" w) rule7_nondegenerate.body →
      Defined I (Function.update env "x" w) rule7_nondegenerate.result := by
    intro w h
    obtain ⟨hc, hx, hu, hv⟩ := hD w h
    simp [rule7_nondegenerate, Defined, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hd]
    exact ⟨⟨fun h => hc (by omega), hx, fun h => hu (by omega)⟩,
      hx, fun h => hv (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · have hE : ∀ w, eval I (Function.update env "x" w) rule7_nondegenerate.result =
      (env "c" * w) ^ (k + 1) * (env "a1" + env "b1" * w ^ j) ^ (q + 1) *
        (env "a2" + env "b2" * w ^ j) ^ (q + 1) *
        (env "a1" * env "a2" * env "c" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rule7_nondegenerate, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule7_nondegenerate.body =
      (env "c" * t) ^ k * (env "a1" + env "b1" * t ^ j) ^ q *
        (env "a2" + env "b2" * t ^ j) ^ q := by
      simp [rule7_nondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule7_nondegenerate.result) =
      fun w => (env "c" * w) ^ (k + 1) * (env "a1" + env "b1" * w ^ j) ^ (q + 1) *
        (env "a2" + env "b2" * w ^ j) ^ (q + 1) *
        (env "a1" * env "a2" * env "c" * (env "m" + 1))⁻¹ from funext hE]
    have hj : j ≠ 0 := fun h => hj0 (by rw [h]; simp)
    have hct : env "c" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2.1 h)
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2.2 h)
      · exact Or.inr (by omega)
    have hct1 : env "c" * t ≠ 0 ∨ 0 ≤ k + 1 := hct.imp_right (by omega)
    have hx0 : t ≠ 0 ∨ 0 ≤ j := hx.imp_right (by omega)
    have hu1 : env "a1" + env "b1" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := hu.imp_right (by omega)
    have hv1 : env "a2" + env "b2" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := hv.imp_right (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by rw [← Toolkit.zpow_add_one_of _ _ hx, sub_add_cancel]
    have hU := ((hasDerivAt_zpow j t hx0).const_mul (env "b1")).const_add (env "a1")
    have hV := ((hasDerivAt_zpow j t hx0).const_mul (env "b2")).const_add (env "a2")
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct1)
      ((hasDerivAt_id' t).const_mul (env "c"))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu1) hU)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv1) hV)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct, Toolkit.zpow_add_one_of _ _ hu, Toolkit.zpow_add_one_of _ _ hv]
    generalize (env "c" * t) ^ k = C
    generalize (env "a1" + env "b1" * t ^ j) ^ q = U
    generalize (env "a2" + env "b2" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    rw [hm] at hd ⊢
    push_cast at hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      (C * U * V * env "c" * T * t * ((k : K) + 1 + (j : K) * ((q : K) + 1))) * hcross +
      (C * U * V * env "c" * env "b1" * env "b2" * T ^ 2 * t ^ 2) * hqj

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real :=
  rubi1132r7Nondeg_holds Interp.real

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex :=
  rubi1132r7Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.2 #3** with `b n (p + 1) ≠ 0`. -/
theorem integrationRec38_rubi1132r3Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
      rule3_nondegenerate.result := by
  intro env hc t hF
  have hbn : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p")
      (.int 1))) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
      (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, hkp] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hpq : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn : I.toInt? (env "n") = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hpq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule3_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ (k + 1) ≠ 0) := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, hkm, hkp, hkn] at h
    refine ⟨h.1, fun hq => ?_⟩
    have := h.2
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ (k + 1) ≠ 0) →
      Defined I (Function.update env "x" w) rule3_nondegenerate.result := by
    intro w h1 h2
    simp [rule3_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hbn]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule3_nondegenerate.result =
        (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rule3_nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule3_nondegenerate.body =
        t ^ k * (env "a" + env "b" * t ^ (k + 1)) ^ q := by
      simp [rule3_nondegenerate, eval, hkm, hkp, hkn]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule3_nondegenerate.result) =
        fun w => (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) *
          (env "b" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ (k + 1) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ (k + 1))
        (env "b" * (((k + 1 : ℤ) : 𝕜) * t ^ (k + 1 - 1))) t :=
      ((hasDerivAt_zpow (k + 1) t hx).const_mul (env "b")).const_add (env "a")
    refine ((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hin).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hn : env "n" = (k : 𝕜) + 1 := by
      rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]
    rw [hn, hpq] at hbn ⊢
    generalize t ^ k = X
    generalize (env "a" + env "b" * t ^ (k + 1)) ^ q = U
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbn]
    ring

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real :=
  integrationRec38_rubi1132r3Nondeg_holds Interp.real

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex :=
  integrationRec38_rubi1132r3Nondeg_holds Interp.complex

/-- **1.1.3.2 #6** with `a c (m + 1) ≠ 0`. -/
theorem integrationRec38_rubi1132r6Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule6_nondegenerate.conditions rule6_nondegenerate.body
      rule6_nondegenerate.result := by
  intro env hc t hF
  have hac : env "a" * env "c" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m")
      (.int 1))) (.int 0)) (by simp [rule6_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1))
    (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [rule6_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_neg_one] at heq
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6_nondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj0 : (j : 𝕜) ≠ 0 := hn ▸ heq.1
  have hqj : ((k : 𝕜) + 1) + ((q : 𝕜) + 1) * j = 0 := by
    have h2 := heq.2
    rw [hn, hp, hm] at h2
    field_simp at h2
    linear_combination h2
  have hD : ∀ w, Defined I (Function.update env "x" w) rule6_nondegenerate.body →
      (k < 0 → env "c" ≠ 0 ∧ w ≠ 0) ∧ (j < 0 → w ≠ 0) ∧
        (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rule6_nondegenerate, Defined, eval, hkm, hkn, hkp] at h
    exact h
  have hDG : ∀ w, (k < 0 → env "c" ≠ 0 ∧ w ≠ 0) → (j < 0 → w ≠ 0) →
      (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rule6_nondegenerate.result := by
    intro w h1 h2 h3
    simp [rule6_nondegenerate, Defined, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hac]
    exact ⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule6_nondegenerate.result =
        (env "c" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "c" * (env "m" + 1))⁻¹ := by
      intro w
      simp [rule6_nondegenerate, eval, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule6_nondegenerate.body =
        (env "c" * t) ^ k * (env "a" + env "b" * t ^ j) ^ q := by
      simp [rule6_nondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule6_nondegenerate.result) =
        fun w => (env "c" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j) ^ (q + 1) *
          (env "a" * env "c" * (env "m" + 1))⁻¹ from funext hE]
    have hj : j ≠ 0 := fun h => hj0 (by rw [h]; simp)
    have hct : env "c" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hct0 : env "c" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (ht.1 h).1 (ht.1 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hct)
      ((hasDerivAt_id' t).const_mul (env "c"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hct0, Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "c" * t) ^ k = C
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    rw [hm] at hac ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hac]
    linear_combination (C * V * env "c" * env "b" * T * t) * hqj

theorem rule6_nondegenerate_real : rule6_nondegenerate.Holds .real :=
  integrationRec38_rubi1132r6Nondeg_holds Interp.real

theorem rule6_nondegenerate_complex : rule6_nondegenerate.Holds .complex :=
  integrationRec38_rubi1132r6Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.2 #27 fails over `ℝ` at `a = 1`, `b = -1`, `x = 0`: the integrand `x² / (1 - x⁴)^(5/4)`
is defined near `0`, and the integrand `(x² (1 - x⁴)^(1/4))⁻¹` of its integral is not defined
  at `0`. -/
theorem rule24_fractional_counterexample_real : ¬rule24.HoldsF .real := by
  intro h
  change AntiderivRecHoldsF Interp.real PowerExt.real "x"
    rule24.conditions rule24.body
      rule24.result rule24.integrals at h
  have h' := h (fun s => if s = "a" then 1 else if s = "b" then -1 else 0) ?_ 0 ?_
  · simp [rule24, DefinedF, evalF, recEnv] at h'
    simp only [PowerCalc.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_rpow_four] at h'
    have h0 := h'.1.2.self_of_nhds
    norm_num at h0
  · simp [rule24, CondF, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one]
    show -(1 : ℝ)⁻¹ < 0
    norm_num
  · simp [rule24, DefinedF, evalF]
    simp only [PowerCalc.real.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_powDefined_iff, Toolkit.real_rpow_four]
    exact ⟨near0.mono fun x hx => Or.inr (Or.inl hx),
      near0.mono fun x hx => Or.inl (Real.rpow_pos_of_pos hx _).ne'⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem add_r {u p r : ℝ} (hp : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k)
    (hr : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, r = k) :
    (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p + r = k) ∧
    PowerExt.real.pow u (p + r) = PowerExt.real.pow u p * PowerExt.real.pow u r := by
  change _ ∧ u ^ (p + r) = u ^ p * u ^ r
  rcases hp with h | ⟨h, k, rfl⟩
  · exact ⟨Or.inl h, Real.rpow_add h p r⟩
  · rcases hr with h | ⟨h, j, rfl⟩
    · exact ⟨Or.inl h, Real.rpow_add h _ r⟩
    · refine ⟨Or.inr ⟨h, k + j, by push_cast; ring⟩, ?_⟩
      rw [← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ h]

theorem mul_r {u p : ℝ} (k : ℤ) (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, p * k = j) ∧
    PowerExt.real.pow u (p * k) = PowerExt.real.pow u p ^ k := by
  change _ ∧ u ^ (p * k) = (u ^ p) ^ k
  rcases h with h | ⟨h, j, rfl⟩
  · exact ⟨Or.inl h, by rw [Real.rpow_mul h.le, Real.rpow_intCast]⟩
  · refine ⟨Or.inr ⟨h, j * k, by push_cast; ring⟩, ?_⟩
    rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

/-- With an integer exponent the power `x^n` moves out of the binomials. -/
theorem rule5_flip_holdsF {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (A : PowerAlg I P) :
    AntiderivRecHoldsF I P "x" rule5.conditions rule5.body rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨k, rfl⟩ := hcs
  obtain ⟨hX, hN, hB⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ :=
    fun x h => by simpa using A.mul_int x n (-1) h
  have hf : ∀ (u v x : 𝕜) (j : ℤ), P.powDefined x n → P.powDefined (u + v * P.pow x n) (j : 𝕜) →
      P.powDefined (v + u * P.pow x (-n)) (j : 𝕜) ∧ P.pow (u + v * P.pow x n) (j : 𝕜) =
        P.pow x n ^ j * P.pow (v + u * P.pow x (-n)) (j : 𝕜) := fun u v x j h h' => by
    have h0 := A.ne_zero _ _ h
    have e : u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := by
      rw [(hn x h).2]
      field_simp
      ring
    have h1 := K.ne_zero _ _ h'
    rw [e] at h1
    exact ⟨K.int_defined _ j (right_ne_zero_of_mul h1), by
      rw [e, K.pow_int, K.pow_int, mul_zpow]⟩
  have he : ∀ x : 𝕜, P.powDefined x m → P.powDefined x n → P.powDefined x (m + n * k) ∧
      P.pow x (m + n * k) = P.pow x m * P.pow x n ^ k := fun x h h' => by
    have := PowerAlg.combo K A 1 k 0 (m + n * k) h h' (by push_cast; ring)
    simpa using this
  refine ⟨⟨(hX.and hN).mono fun x h => (he x h.1 h.2).1, hN.mono fun x h => (hn x h).1,
    (hN.and hB).mono fun x h => (hf a b x k h.1 h.2).1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have hx := hX.self_of_nhds
  have h1 := hN.self_of_nhds
  rw [(he t hx h1).2, (hf a b t k h1 hB.self_of_nhds).2]
  ring

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rule5_flip_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rule5_flip_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.2 #12: rewriting as the same integral. -/
theorem rubi1132r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi1132r12_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi1132r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1132r13` with the condition `a ≠ 0`. -/
def rule13_nondegenerate : CRule :=
  { rule13 with
    id := rule13.id ++ "_nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #13: rewriting as another integral. -/
theorem rubi1132r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (al : PowerAlg I P) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
        rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, rule13, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlg.combo K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp' (f := fun v => v) hd2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd3.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlg.combo K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t m = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz3 : a + b * W6 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real
  :=
  rubi1132r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real OrdCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF
  .complex :=
  rubi1132r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    OrdCalc.complex

end

section
open OSR OSR.Calculus

/-- `rubi1132r15` with the condition `a ≠ 0`. -/
def rule15_nondegenerate : CRule :=
  { rule15 with
    id := rule15.id ++ "_nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.2 #15: raising `p` by 1. -/
theorem rubi1132r15Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body
        rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, rule15, CondF,
    DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, -⟩, ⟨hn2, ho1⟩, hn3, hn4⟩ := hcs
  have hn1 := K.ne_of_closed_neg_one hn1
  have hn2 := K.ne_of_closed_neg_one hn2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_shift hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real
  :=
  rubi1132r15Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real OrdCalc.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF
  .complex :=
  rubi1132r15Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex OrdCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.rubi1132r83Lower _root_.OSR.Rubi.S1_1_3_2.rule108_endpoint
  _root_.OSR.Toolkit.scaleReduction_product _root_.OSR.Toolkit.reduced _root_.OSR.Toolkit.leading
  _root_.OSR.Toolkit.scaleReduction_coeff _root_.OSR.Toolkit.weight _root_.OSR.Toolkit.scaleSplit_shifted _root_.OSR.Toolkit.Statements.halfLog
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #4: an elementary antiderivative for `m = 2 n - 1` when `a2 b1 + a1 b2 = 0`. -/
theorem rubi1132r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
      rule4_nondegenerate.result := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, rfl, -, ⟨⟨hb1, hb2⟩, hn⟩, hp⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
      (2 * b1 * b2 * n * (p + 1))⁻¹ using 1
  · funext v; simp only [Pi.mul_apply]; ring
  have hX2 : P.pow t (2 * n + -1) = P.pow t n * P.pow t n / t := by
    have h := (combine t n n 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [K.pow_add_neg_one _ hN0, show 2 * n = n + n * ((1 : ℤ) : 𝕜) by push_cast; ring, h, zpow_one]
  rw [hX2, K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (a1 + b1 * P.pow t n) p = U, P.pow (a2 + b2 * P.pow t n) p = W
  generalize P.pow t n = y at *
  generalize hzA : a1 + b1 * y = Az at hA0 ⊢
  generalize hzC : a2 + b2 * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-y * U * W) * hrel

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi1132r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi1132r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

/-- #7: an elementary antiderivative for `m + 1 = -2 n (p + 1)` when `a2 b1 + a1 b2 = 0`. -/
theorem rubi1132r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, ⟨hn, hm⟩, -, ⟨⟨ha1, ha2⟩, hc⟩, hm1⟩ := hcs
  have hn2 := hn.elim (mul_ne_zero (two_ne_zero (α := 𝕜))) (K.ne_zero _ _)
  have hm' : m + 1 = -(2 * n * (p + 1)) := by
    linear_combination 2 * n * hm - (m + 1) * mul_inv_cancel₀ hn2
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hN0 := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_one hx
  have hCi := hC.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, ?_⟩
  convert ((K.hasDerivAt_scale hXi.self_of_nhds).mul
    ((K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds))).const_mul (a1 * a2 * c * (m + 1))⁻¹
      using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one p hC0]
  generalize P.pow (c * t) m = X
  rw [hm'] at hm1 ⊢
  have hn0 := right_ne_zero_of_mul hn2
  have hp1 : p + 1 ≠ 0 := fun h => hm1 (by simp [h])
  generalize P.pow (a1 + b1 * P.pow t n) p = U, P.pow (a2 + b2 * P.pow t n) p = W
  generalize P.pow t n = y at *
  generalize hzA : a1 + b1 * y = Az at hA0 ⊢
  generalize hzC : a2 + b2 * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-X * U * W * y) * hrel

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi1132r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi1132r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- Release #1: `(a1 + b1 x^n)^p (a2 + b2 x^n)^p = (a1 a2 + b1 b2 x^(2 n))^p` when
`a2 b1 + a1 b2 = 0`. -/
theorem r1132c1_holdsF (I : Interp 𝕜) (P : PowerExt I) (_ : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body
      rule1.result rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have h2n (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n * P.pow x n := by
    have := combine x n n 1 h h
    rwa [zpow_one, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this
  have hs (x : 𝕜) (h : P.powDefined x n) : a1 * a2 + b1 * b2 * P.pow x (2 * n) =
      (a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) := by
    rw [(h2n x h).2]
    linear_combination -P.pow x n * hrel
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x n) p h1 h2 hrel
  refine ⟨⟨hX, hN.mono fun x h => (h2n x h).1, (hN.and (hA.and hC)).mono fun x h =>
    (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1⟩, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hN.self_of_nhds, (hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem rule1_fractional_real : rule1.HoldsF .real :=
  r1132c1_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast Toolkit.real_pow_product

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  r1132c1_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast Toolkit.complex_pow_product

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

theorem rule9_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule9.x rule9.conditions rule9.body rule9.result
      rule9.integrals rule9.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.power K A hv (K.int_div_of_two hn (hc _
    (List.mem_of_getElem? (i := 1) rfl))) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .power_self)) (.var rfl) (by decide))

theorem rule9_fractional_real : CRule.HoldsF rule9 .real :=
  rule9_substF PowerCalc.real PowerAlg.real

theorem rule9_fractional_complex : CRule.HoldsF rule9 .complex :=
  rule9_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2,
      env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, k1, hi1⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 := by linear_combination (norm := (field_simp; ring)) (2 * n) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H10)).2 (by linear_combination hq1)
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1) (r := P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) * x) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1 + -1) (r := P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift₂ (v := x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 2
      * n) (r := P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1)
      * P.pow x n ^ 2) 1 2 0 H11 H12
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p
      * (a2 + b2 * P.pow x n)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H3)
      (by linear_combination ((-1) * 2 * n) * h)
  have hn2 : -(a2 * b1) / b2 * a2 * ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1) = (2
        * b1 * n * a2 ^ 2 * (p - (k1 : 𝕜) + 1)) / (b2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))
        (pow_ne_zero _ H9)) (hn1)) (H10)
  refine ⟨⟨⟨hp4.1, H12, H13⟩, H12, H15⟩, ⟨⟨⟨⟨hp1.1, H12, hp5.1⟩, H12, hp6.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1 ≠ 0 := by
    rw [show (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1 = (-2) * n
        * (p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  generalize P.pow x n = X1 at *
  generalize P.pow x ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_fractional_real : rule14.HoldsF .real := rule14_reduction Laws.real

theorem rule14_fractional_complex : rule14.HoldsF .complex := rule14_reduction Laws.complex

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p,
      env "a2" = a2, env "b2" = b2 at *
  obtain ⟨hq1, ⟨H1, k1, hi1⟩, ⟨H2, Ho1⟩, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : m = (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 := by linear_combination (norm := (field_simp; ring)) (2 * n) * hi1
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H11)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13, H14⟩, H15, H16⟩ := hF
  have hp1 := L.shift (v := c * x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1) (r := P.pow (c * x) ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) * (c
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := (-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1 + 1 + -1) (r := P.pow (c * x) ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2
      * n - 1)) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p * (-(a2 * b1) / b2 + b1 * P.pow x n)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1) (r := P.pow (a2 + b2 * P.pow x n) p
      * (a2 + b2 * P.pow x n)) 1 1 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x n) (e := p + 1 + -1) (r := P.pow (-(a2
      * b1) / b2 + b1 * P.pow x n) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := a2 + b2 * P.pow x n) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x n) p) 1 0 H16 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H3) (by linear_combination h)
  have hn2 : 2 * (-(a2 * b1) / b2) * a2 * c * n * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * c * n * (p + 1) = ((-2) * b1 * c * n * (p + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (H7)) (H4)) (H8)) (hn1)) (pow_ne_zero _ H10)) (H11)
  have hn3 : 2 * (-(a2 * b1) / b2) * a2 * n * (p + 1) ≠ 0 := by
    rw [show 2 * (-(a2 * b1) / b2) * a2 * n * (p + 1) = ((-2) * b1 * n * (p + 1)
        * a2 ^ 2) / (b2) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (H8))
        (hn1)) (pow_ne_zero _ H10)) (H11)
  refine ⟨⟨⟨H12, H13, hp4.1⟩, H13, hp5.1⟩, ⟨⟨⟨⟨hp1.1, H13, hp4.1⟩, H13, hp5.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow (c * x) ((-1) * 2 * n * p + 2 * n * (k1 : 𝕜) - 2 * n - 1) = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_reduction Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule25_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.reduction (derivative% rule25) rfl (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨-, ⟨k1, hi1⟩, Hg1, H1, H2, H3⟩ := hc
  obtain rfl : m = 4 * (k1 : 𝕜) + 2 := by linear_combination 4 * hi1
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (Laws.not_int 5 4 (by decide) (by norm_num))
  have hz1 : x ^ (4 * k1 + 2) = (x ^ k1) ^ 4
      * x ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 2 (by ring)
          (by simp only [zpow_ofNat])
  have hp1 := L.int_pow (v := x) (e := 4 * (k1 : 𝕜) + 2) (r := (x ^ k1) ^ 4 * x ^ 2) (4
      * k1 + 2) (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1 - 1) = (x ^ k1) ^ 4
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 3) (r := (x ^ k1) ^ 4 * x⁻¹) (4
      * k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp3 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := P.pow (a + b * x ^ 4) (5 * 4⁻¹)
      * (a + b * x ^ 4)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : x ^ (4 * k1 - 2) = (x ^ k1) ^ 4
      * (x ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H4) 4 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp4 := L.int_pow (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 3 + -1) (r := (x ^ k1) ^ 4
      * (x ^ 2)⁻¹) (4 * k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := P.pow (a + b * x ^ 4) (5
      * 4⁻¹) * ((a + b * x ^ 4) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := 4 * (k1 : 𝕜) + 2 + -1 * 4) (r := (x ^ k1) ^ 4
      * (x ^ 2)⁻¹) (4 * k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : 2 * (k1 : 𝕜) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 - 1 ≠ 0)
  have hx1 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn2 : b * (4 * (k1 : 𝕜) + 2 + -1 * 4) * (P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b
      * x ^ 4)⁻¹) ≠ 0 := by
    rw [show b * (4 * (k1 : 𝕜) + 2 + -1 * 4) * (P.pow (a + b * x ^ 4) (5 * 4⁻¹) * (a + b
        * x ^ 4)⁻¹) = (2 * P.pow (a + b * x ^ 4) (5 * 4⁻¹) * b * (2 * (k1 : 𝕜) - 1)) / ((a + b
        * x ^ 4)) by (generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H3)) (hn1))
        ((L.pow.ne_zero _ _ H5))
  have hn3 : b * (4 * (k1 : 𝕜) + 2 + -1 * 4) ≠ 0 := by
    rw [show b * (4 * (k1 : 𝕜) + 2 + -1 * 4) = 2 * b * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp6.1, Or.inr H5, H6⟩, ⟨⟨hp2.1, Or.inr hp3.1, hn2⟩, hn3⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn4 : 4 * (k1 : 𝕜) + 2 + -1 * 4 ≠ 0 := by
    rw [show 4 * (k1 : 𝕜) + 2 + -1 * 4 = 2 * (2 * (k1 : 𝕜) - 1) by ring]
    exact mul_ne_zero (by norm_num) (hn1)
  have hx3 : a + b * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (a + b * x ^ 4) (5 * 4⁻¹) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : 4 * (k1 : 𝕜) + 2 + -1 * 4 = D1 at *
  generalize eD2 : a + b * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule25_fractional_real : rule25.HoldsF .real := rule25_reduction Laws.real

theorem rule25_fractional_complex : rule25.HoldsF .complex := rule25_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_2.rule13_fractional_complex : OSR.Rubi.S1_1_3_2.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_2.rule13, OSR.Rubi.S1_1_3_2.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_2.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule13_fractional_real : OSR.Rubi.S1_1_3_2.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_2.rule13, OSR.Rubi.S1_1_3_2.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_2.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_2.rule15_fractional_complex : OSR.Rubi.S1_1_3_2.rule15.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_2.rule15, OSR.Rubi.S1_1_3_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_2.rule15_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule15_fractional_real : OSR.Rubi.S1_1_3_2.rule15.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule15_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_2.rule15, OSR.Rubi.S1_1_3_2.rule15_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_2.rule15_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_2.rule3_complex : OSR.Rubi.S1_1_3_2.rule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule3, OSR.Rubi.S1_1_3_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule3_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_2.rule3_fractional_complex : OSR.Rubi.S1_1_3_2.rule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule3, OSR.Rubi.S1_1_3_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule3_fractional_real : OSR.Rubi.S1_1_3_2.rule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule3, OSR.Rubi.S1_1_3_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_2.rule3_real : OSR.Rubi.S1_1_3_2.rule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule3, OSR.Rubi.S1_1_3_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule3_nondegenerate_real

theorem OSR.Rubi.S1_1_3_2.rule4_complex : OSR.Rubi.S1_1_3_2.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule4, OSR.Rubi.S1_1_3_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule4_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_2.rule4_fractional_complex : OSR.Rubi.S1_1_3_2.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule4, OSR.Rubi.S1_1_3_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule4_fractional_real : OSR.Rubi.S1_1_3_2.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule4, OSR.Rubi.S1_1_3_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_2.rule4_real : OSR.Rubi.S1_1_3_2.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b1")) (.var "b2")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule4, OSR.Rubi.S1_1_3_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h1 := h (.eq (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      have h6 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule4_nondegenerate_real

theorem OSR.Rubi.S1_1_3_2.rule6_complex : OSR.Rubi.S1_1_3_2.rule6.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_2.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule6, OSR.Rubi.S1_1_3_2.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule6_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_2.rule6_fractional_complex : OSR.Rubi.S1_1_3_2.rule6.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule6, OSR.Rubi.S1_1_3_2.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule6_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule6_fractional_real : OSR.Rubi.S1_1_3_2.rule6.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule6, OSR.Rubi.S1_1_3_2.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule6_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_2.rule6_real : OSR.Rubi.S1_1_3_2.rule6.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_2.rule6_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule6, OSR.Rubi.S1_1_3_2.rule6_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule6])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule6_nondegenerate_real

theorem OSR.Rubi.S1_1_3_2.rule7_complex : OSR.Rubi.S1_1_3_2.rule7.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule7, OSR.Rubi.S1_1_3_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule7_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_2.rule7_fractional_complex : OSR.Rubi.S1_1_3_2.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule7, OSR.Rubi.S1_1_3_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_2.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_2.rule7_fractional_real : OSR.Rubi.S1_1_3_2.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule7, OSR.Rubi.S1_1_3_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_2.rule7_real : OSR.Rubi.S1_1_3_2.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_2.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_2.rule7, OSR.Rubi.S1_1_3_2.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))) (.var "p")) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h2 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h5 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      have h6 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_2.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_2.rule7_nondegenerate_real
