module

public import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.C1.S1_2_2_1.Proofs1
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
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.IntegrationRec172
public import OSR.Interp
public import OSR.RecLin
public import OSR.Registry
public import OSR.Rubi.C9.S9_1List.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.MathlibImports
public import OSR.TrinomialPrimitive
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 9.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S9_1List

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 9.1 #9 when 2 c ≠ 0 -/
def listRule9_constantTimesLinearNondegenerate : CRule where
  id := "integration.constant_times_linear_nondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "a") (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7010
  description := "RUBI 9.1 #9 when 2 c ≠ 0"
  provenance := Toolkit.Helpers.integrationRec37_migrated "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9" "9 Miscellaneous/9.1 Integrand simplification rules.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **9.1 #9** with `2 c ≠ 0`. -/
theorem constTimesLinearNondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" listRule9_constantTimesLinearNondegenerate.conditions listRule9_constantTimesLinearNondegenerate.body
      listRule9_constantTimesLinearNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [listRule9_constantTimesLinearNondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) listRule9_constantTimesLinearNondegenerate.result =
      env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ := by
    intro w
    simp [listRule9_constantTimesLinearNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [listRule9_constantTimesLinearNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) listRule9_constantTimesLinearNondegenerate.result) =
        fun w => env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ from funext hE]
    refine ((((((hasDerivAt_id' t).const_mul (env "c")).const_add (env "b")).pow 2).const_mul
      (env "a")).mul_const _).congr_deriv ?_
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    simp [listRule9_constantTimesLinearNondegenerate, eval]
    field_simp

theorem listRule9_constantTimesLinearNondegenerate_real : listRule9_constantTimesLinearNondegenerate.Holds .real :=
  constTimesLinearNondeg_holds Interp.real

theorem listRule9_constantTimesLinearNondegenerate_complex : listRule9_constantTimesLinearNondegenerate.Holds .complex :=
  constTimesLinearNondeg_holds Interp.complex

end

end OSR.Rubi.S9_1List

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S9_1List.listRule9_constantTimesLinear_complex : OSR.Rubi.S9_1List.listRule9_constantTimesLinear.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear, OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate_complex

theorem OSR.Rubi.S9_1List.listRule9_constantTimesLinear_real : OSR.Rubi.S9_1List.listRule9_constantTimesLinear.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear, OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule9_constantTimesLinear])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S9_1List.listRule9_constantTimesLinearNondegenerate_real

theorem OSR.Rubi.S9_1List.listRule27_complex : OSR.Rubi.S9_1List.listRule27.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_2_1.rule3_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S9_1List.listRule27, OSR.Rubi.S1_2_2_1.rule3_nondegenerate, OSR.Rubi.S1_2_2_1.rule3]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_2_1.rule3_nondegenerate_complex

theorem OSR.Rubi.S9_1List.listRule27_real : OSR.Rubi.S9_1List.listRule27.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_2_1.rule3_nondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [OSR.Rubi.S9_1List.listRule27, OSR.Rubi.S1_2_2_1.rule3_nondegenerate, OSR.Rubi.S1_2_2_1.rule3]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h1 := h (.int (.var "p")) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S9_1List.listRule27])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_2_1.rule3_nondegenerate_real
