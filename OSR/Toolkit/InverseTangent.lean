module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Inverse tangent and cotangent, also of hyperbolic functions, and corrected rules -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv

theorem hasDerivAt_arctan_tanh (z : ℝ) :
    HasDerivAt (fun w => Real.arctan (Real.tanh w)) (OSR.Fn.sech (2*z)) z := by
  have hd := (OSR.SymDeriv.Calc.real.tanh z trivial).hasDerivAt
  change HasDerivAt Real.tanh (1 / Real.cosh z ^ (2:ℤ)) z at hd
  apply ((Real.hasDerivAt_arctan _).comp z hd).congr_deriv
  rw [OSR.Fn.sech, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos z).ne'
  have hh : Real.cosh z ^ 2 + Real.sinh z ^ 2 ≠ 0 := by positivity
  field_simp [hc, hh]

theorem hasDerivAt_arctan_coth (z : ℝ) (hz : Real.sinh z ≠ 0) :
    HasDerivAt (fun w => Real.arctan (OSR.Fn.coth w)) (-OSR.Fn.sech (2*z)) z := by
  have hd := (OSR.RealDerivatives.coth_strict hz).hasDerivAt
  apply ((Real.hasDerivAt_arctan _).comp z hd).congr_deriv
  rw [OSR.Fn.coth, OSR.Fn.sech, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hc := (Real.cosh_pos z).ne'
  have hh : Real.cosh z ^ 2 + Real.sinh z ^ 2 ≠ 0 := by positivity
  field_simp [hc, hz, hh]
  ring

end

end OSR.Toolkit

namespace OSR.Lp41HyperAngles

section
open OSR OSR.Calculus OSR.SymDeriv

theorem cotTanh (z : ℝ) (hz : Real.tanh z ≠ 0) :
    HasDerivAt (fun w => Real.arctan (Real.tanh w)⁻¹) (-Fn.sech (2*z)) z := by
  have hs : Real.sinh z ≠ 0 := by
    intro h
    apply hz
    simp [Real.tanh_eq_sinh_div_cosh, h]
  simpa [Fn.coth, one_div] using Toolkit.hasDerivAt_arctan_coth z hs

theorem cotCoth (z : ℝ) :
    HasDerivAt (fun w => Real.arctan (Fn.coth w)⁻¹) (Fn.sech (2*z)) z := by
  simpa [Fn.coth, one_div] using Toolkit.hasDerivAt_arctan_tanh z

end

end OSR.Lp41HyperAngles

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def r310 : CRule where
  id := "integration.release4173_5_3_4_r53"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:53"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "f") (.int (2)))) (.pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.int (-1)))))]
  conditions := [.gt (.var "p") (.int (0)), .gt (.var "m") (.int (1))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  priority := 5542
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#53", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r312 : CRule where
  id := "integration.release4173_5_3_4_r79"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:79"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (2))) (.int (0)), .gt (.int (-1)) (.var "p")]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  priority := 5568
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#79", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r313 : CRule where
  id := "integration.release4173_5_3_4_r81"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:81"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")), .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (3))) (.int (0)), .gt (.var "p") (.int (0)), .ne (.var "m") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  priority := 5570
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#81", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

theorem atanRel : Rel I E (Statements.lp40HyperRules_atan leftArg) (Statements.lp40HyperRules_atan rightArg) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := inverseRel I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg I.arctan eq⟩

end

section
open OSR OSR.Calculus Filter Topology

theorem cotDegenerate (c d e z : ℝ) (g:c^2*d^2+e^2=0) (den:d+e*z≠0) (hc:c≠0) : False := by
  have sq : (c*d)^2+e^2=0 := by rwa [mul_pow]
  have ez : e=0 := by nlinarith [sq_nonneg (c*d),sq_nonneg e]
  have cd : c*d=0 := by nlinarith [sq_nonneg (c*d)]
  exact den (by simp [(mul_eq_zero.mp cd).resolve_left hc,ez])

end

end OSR.Toolkit

namespace OSR.NextInv

section

theorem addPowers (d t : ℝ) (m n : ℤ) (hd : d≠0)
    (hm : m<0 → t≠0) (hn : n<0 → t≠0) :
    (d*t)^(m+n)=(d*t)^m*(d^n*t^n) := by
  by_cases ht : t=0
  · have hm0 : 0 ≤ m := by by_contra! hh; exact hm hh ht
    have hn0 : 0 ≤ n := by by_contra! hh; exact hn hh ht
    lift m to ℕ using hm0
    lift n to ℕ using hn0
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      pow_add, mul_pow d t n]
  · rw [zpow_add₀ (mul_ne_zero hd ht), mul_zpow d t n]

end

end OSR.NextInv
