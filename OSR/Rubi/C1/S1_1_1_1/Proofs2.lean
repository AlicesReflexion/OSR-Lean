module

public import OSR.Toolkit.WeakerConditions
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
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_1.Lemmas
public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Rubi.C1.S1_2_1_2.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_1_1

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.CondF _root_.OSR.FractionalPower.DefinedF _root_.OSR.FractionalPower.evalF _root_.OSR.FractionalPower.PowerExt.real _root_.OSR.FractionalPower.PowerExt.complex _root_.OSR.Interp.real
  _root_.OSR.Interp.complex Function.update _root_.OSR.Toolkit.Statements.trinomialWeight_coeff _root_.OSR.Toolkit.Statements.trinomialWeight_weight
  _root_.OSR.Toolkit.Statements.trinomial _root_.OSR.Toolkit.Statements.xn _root_.OSR.Toolkit.Statements.total _root_.OSR.Rubi.S1_2_1_2.rule1

/-- Release 1.1.1.1 #37: at `i = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains a power of `x` with exponent in `1/2 + ℤ`. -/
theorem rule37_fractional_counterexample_real : ¬rule37.HoldsF .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "i" then 2 else 1
  have hcs : ∀ c ∈ rule37.conditions, FractionalPower.CondF Interp.real FractionalPower.PowerExt.real env c := by
    simp [rule37, env]
    exact fun k hk => S1.not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), FractionalPower.DefinedF Interp.real FractionalPower.PowerExt.real (Function.update env "x" v)
      rule37.body := by
    simp [rule37, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule37, env] at hI
  exact hI.elim (by norm_num) (S1.not_int (3) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rule37_fractional_counterexample_complex : ¬rule37.HoldsF .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "i" then 2 else 1
  have hcs : ∀ c ∈ rule37.conditions, FractionalPower.CondF Interp.complex FractionalPower.PowerExt.complex
      env c := by
    simp [rule37, env]
    exact fun k hk => S1.not_int 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), FractionalPower.DefinedF Interp.complex FractionalPower.PowerExt.complex (Function.update env "x" v)
      rule37.body := by
    simp [rule37, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      complex_sq.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rule37, env] at hI
  exact hI.elim S1.neg_one_notMem (S1.not_int (3) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.power` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem power_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivHoldsUnderF I P "x" listRule2.conditions listRule2.body
      listRule2.result := by
  intro env hcs t hF
  simp [listRule2, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF] at hcs hF ⊢
  have hm : env "m" + 1 ≠ 0 := fun h => hcs (by linear_combination h)
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0
  refine ⟨⟨hF.mono fun v hv => K.defined_of_eq 1 hv (by push_cast; ring), Or.inl hm⟩, ?_⟩
  convert (K.hasDerivAt_var (K.defined_of_eq 1 h0 (by push_cast; ring) : P.powDefined t (env "m" + 1))).mul_const (P.pow (env "m" + 1) (-1)) using 1
  rw [K.pow_neg_one, K.pow_eq 1 ht (show env "m" + 1 = env "m" + ((1:ℤ):𝕜) by push_cast; ring)]
  field_simp

theorem listRule2_fractional_real : listRule2.HoldsF .real :=
  power_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule2_fractional_complex : listRule2.HoldsF .complex :=
  power_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b x)^m = (a + b x)^(m+1)/(b (m+1)), when b (m+1) ≠ 0 -/
def listRule4_linearPowerNondegenerate : CRule where
  id := "integration.linear_power_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 7000
  description := "∫ (a + b x)^m = (a + b x)^(m+1)/(b (m+1)), when b (m+1) ≠ 0"
  provenance := Toolkit.Helpers.integrationRec37_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.linear_power_nondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerCalc`. -/
theorem direct_linearPowerNondeg_holds (I : Interp 𝕜) (P : FractionalPower.PowerExt I) (K : FractionalPower.PowerCalc I P) :
    FractionalPower.AntiderivHoldsUnderF I P "x" listRule4_linearPowerNondegenerate.conditions listRule4_linearPowerNondegenerate.body
      listRule4_linearPowerNondegenerate.result := by
  intro env hcs t hF
  simp [listRule4_linearPowerNondegenerate, FractionalPower.CondF, FractionalPower.DefinedF, FractionalPower.evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨-, hb, hm⟩ := hcs
  have h0 := hF.self_of_nhds
  have hA := K.ne_zero _ _ h0
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert (K.hasDerivAt_affine (K.defined_add_one h0)).mul_const (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, K.pow_add_one m hA]
  field_simp

theorem listRule4_linearPowerNondegenerate_fractional_real : listRule4_linearPowerNondegenerate.HoldsF .real :=
  direct_linearPowerNondeg_holds Interp.real FractionalPower.PowerExt.real FractionalPower.PowerCalc.real

theorem listRule4_linearPowerNondegenerate_fractional_complex : listRule4_linearPowerNondegenerate.HoldsF .complex :=
  direct_linearPowerNondeg_holds Interp.complex FractionalPower.PowerExt.complex FractionalPower.PowerCalc.complex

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem flat_holds (C : Calc I) : listRule4_linearPowerConstant.HoldsIn I := by
  show AntiderivHoldsUnder I "x" listRule4_linearPowerConstant.conditions listRule4_linearPowerConstant.body listRule4_linearPowerConstant.result
  refine antideriv_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [listRule4_linearPowerConstant])
  norm_num [Cond.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [listRule4_linearPowerConstant, Toolkit.Statements.linearParts_affine, Defined, eval, hm] at h
  norm_num [listRule4_linearPowerConstant, Toolkit.Statements.linearParts_affine, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [listRule4_linearPowerConstant, Toolkit.Statements.linearParts_affine, Toolkit.Statements.constantPower, Defined, Ok, d, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem listRule4_linearPowerConstant_real : listRule4_linearPowerConstant.Holds .real :=
  flat_holds Calc.real

theorem listRule4_linearPowerConstant_complex : listRule4_linearPowerConstant.Holds .complex :=
  flat_holds Calc.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample.**  Near `-1`, `1 · x^(-1)` is defined, but `ln(-1)` is
not (`transc1#ln` is defined on the positive reals). -/
theorem listRule1_counterexample_real : ¬ listRule1.Holds .real := by
  show ¬ AntiderivHoldsUnder Interp.real "x" [] listRule1.body listRule1.result
  rw [antiderivHoldsUnder_nil]
  refine not_antiderivHolds (fun _ => 0) (-1) ?_ ?_
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℝ) ≠ 0)] with v hv
    simp only [listRule1, Defined, eval, Interp.toInt?_cast]
    simp [Function.update_self, hv]
  · simp [listRule1, Defined, eval, Interp.real]

theorem listRule2_real : listRule2.Holds .real := Toolkit.power_holds Interp.real

theorem listRule2_complex : listRule2.Holds .complex := Toolkit.power_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

/-- **Counterexample** to `∫ 1/x = log x` over ℂ, at the cut: near `x = -1`
the integrand is defined, but `log` is not continuous at `-1`. -/
theorem listRule1_counterexample_complex : ¬ listRule1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" [] listRule1.body listRule1.result
  rw [antiderivHoldsUnder_nil]
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined Interp.complex (Function.update (fun _ => 0) "x" v)
      listRule1.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [listRule1, Defined, eval, Interp.complex, Toolkit.intValue_neg_one, hv]
  have hc := (h (fun _ => 0) (-1) hF).2.continuousAt
  apply Toolkit.not_continuous_clog (fun _ l => l) (by fun_prop) (by
    intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
  convert hc using 1
  funext w
  simp [listRule1, eval, Interp.complex]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.1 #4** with `b (m + 1) ≠ 0`. -/
theorem integrationRec37_linearPowerNondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule4_linearPowerNondegenerate.conditions listRule4_linearPowerNondegenerate.body
      listRule4_linearPowerNondegenerate.result := by
  intro env hc t hF
  have hbm : env "b" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [listRule4_linearPowerNondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [listRule4_linearPowerNondegenerate, Defined, eval, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) listRule4_linearPowerNondegenerate.body ↔
      (k < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [listRule4_linearPowerNondegenerate, Defined, eval, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) listRule4_linearPowerNondegenerate.result ↔
      (k + 1 < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [listRule4_linearPowerNondegenerate, Defined, eval, hk1, Toolkit.toInt_neg_one, hbm]
  have hE : ∀ w, eval I (Function.update env "x" w) listRule4_linearPowerNondegenerate.result =
      (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 1))⁻¹ := by
    intro w
    simp [listRule4_linearPowerNondegenerate, eval, hk1, Toolkit.toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) listRule4_linearPowerNondegenerate.body =
      (env "a" + env "b" * t) ^ k := by
    simp [listRule4_linearPowerNondegenerate, eval, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hfun : (fun w => eval I (Function.update env "x" w) listRule4_linearPowerNondegenerate.result) =
        fun w => (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 1))⁻¹ := funext hE
    rw [hEF, hfun]
    refine ((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hne)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a"))).mul_const _).congr_deriv ?_
    rw [add_sub_cancel_right]
    rw [hmk] at hbm ⊢
    have hb0 : env "b" ≠ 0 := left_ne_zero_of_mul hbm
    have hk0 : (k : 𝕜) + 1 ≠ 0 := right_ne_zero_of_mul hbm
    push_cast
    field_simp

theorem listRule4_linearPowerNondegenerate_real : listRule4_linearPowerNondegenerate.Holds .real :=
  integrationRec37_linearPowerNondeg_holds Interp.real

theorem listRule4_linearPowerNondegenerate_complex : listRule4_linearPowerNondegenerate.Holds .complex :=
  integrationRec37_linearPowerNondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem listRule5_fractional_real : CRule.HoldsF listRule5 .real :=
  antiderivSubstHoldsF_linear PowerCalc.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem listRule5_fractional_complex : CRule.HoldsF listRule5 .complex :=
  antiderivSubstHoldsF_linear PowerCalc.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi.S1_1_1_1

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_1_1.listRule4_linearPower_complex : OSR.Rubi.S1_1_1_1.listRule4_linearPower.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate_complex

theorem OSR.Rubi.S1_1_1_1.listRule4_linearPower_fractional_complex : OSR.Rubi.S1_1_1_1.listRule4_linearPower.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_1_1.listRule4_linearPower_fractional_real : OSR.Rubi.S1_1_1_1.listRule4_linearPower.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate_fractional_real

theorem OSR.Rubi.S1_1_1_1.listRule4_linearPower_real : OSR.Rubi.S1_1_1_1.listRule4_linearPower.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_1_1_1.listRule4_linearPower, OSR.Toolkit.Statements.Helpers.neMinusOne, OSR.Toolkit.Statements.Helpers.integration_v])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_1_1.listRule4_linearPowerNondegenerate_real
