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
public import OSR.Rubi.C1.S1_1_1_1.Proofs1
public import OSR.Rubi.C4.S4_7_8.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.MiscellaneousTrigonometric
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.TrigonometricValues
public import OSR.TrinomialPrimitive
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_7_8

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem nearNonzero {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

theorem realNonzero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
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
       all_goals first | (apply _root_.OSR.Rubi.S4_7_8.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

theorem argDn : Complex.I/2 * (-((Real.pi:ℂ)*Complex.I)) = (Real.pi:ℂ)/2 := by
  rw [mul_neg,Toolkit.argUp,neg_neg]

noncomputable def sample2 (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rule13_powerSinLogNondegenerate : CRule where
  id := "integration.power_sin_log_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9133
  description := "∫ (e x)^m sin(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.Helpers.integrationRec95_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:11" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#11"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rule13_powerSinLogNondegenerate_counterexample_complex : ¬ rule13_powerSinLogNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rule13_powerSinLogNondegenerate.conditions, c.Holds Interp.complex sample2 := by
    norm_num [rule13_powerSinLogNondegenerate, Cond.Holds, Defined, eval, Interp.complex, sample2, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample2 "x" u) rule13_powerSinLogNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, sample2, hu]
  have hc := (valid sample2 guard _ source).2.continuousAt
  norm_num [rule13_powerSinLogNondegenerate, eval, Interp.complex, sample2, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3) + -(Complex.I / 2 * p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3))
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.argUp,argDn, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq

noncomputable def sample3 (s : String) : ℂ := if s="a" ∨ s="m" then 0 else if s="b" then Complex.I / 2 else 1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0 -/
def rule14_powerCosLogNondegenerate : CRule where
  id := "integration.power_cos_log_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9134
  description := "∫ (e x)^m cos(d (a + b log(c x^n))), when b² d² e n² + e (m + 1)² ≠ 0"
  provenance := Toolkit.Helpers.integrationRec95_migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:12" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#12"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- counterexample: The source is defined near −1, but the boundary values of the proposed primitive above and below the branch cut differ. -/
theorem rule14_powerCosLogNondegenerate_counterexample_complex : ¬ rule14_powerCosLogNondegenerate.Holds .complex := by
  intro valid
  have guard : ∀ c ∈ rule14_powerCosLogNondegenerate.conditions, c.Holds Interp.complex sample3 := by
    norm_num [rule14_powerCosLogNondegenerate, Cond.Holds, Defined, eval, Interp.complex, sample3, div_pow, Complex.I_sq]
  have source : ∀ᶠ u in 𝓝 (-1:ℂ), Defined Interp.complex (Function.update sample3 "x" u) rule14_powerCosLogNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with u hu
    norm_num [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, sample3, hu]
  have hc := (valid sample3 guard _ source).2.continuousAt
  norm_num [rule14_powerCosLogNondegenerate, eval, Interp.complex, sample3, div_pow, Complex.I_sq] at hc
  let P (p : ℂ × ℂ) := p.1 * Complex.cos (Complex.I / 2 * p.2) * (4 / 3) + Complex.I / 2 * p.1 * Complex.sin (Complex.I / 2 * p.2) * (4 / 3)
  have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
  dsimp only [P] at eq
  norm_num [Toolkit.argUp,argDn, div_pow, Complex.I_sq, Complex.sin_pi_div_two, Complex.cos_pi_div_two] at eq
  exact Complex.I_ne_zero (by linear_combination (3/4:ℂ)*eq)

end

section
open OSR OSR.Calculus Filter Topology

/-- The extra guard is the period of the complex exponential; no imaginary literal is needed. -/
def noMonodromy : Cond :=
  .or (.eq (.var "n") (.int 0))
    (.eq (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.const .pi)) (.app2 .mul (.var "b") (.var "d")))) (.int 1))

theorem trigMonomial (a b c d t : ℂ) (j : ℤ) (hy : c*t^j ≠ 0)
    (guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(b*d))=1) :
    HasDerivAt (fun z => Complex.sin (d*(a+b*Complex.log (c*z^j))))
      (Complex.cos (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t ∧
    HasDerivAt (fun z => Complex.cos (d*(a+b*Complex.log (c*z^j))))
      (-Complex.sin (d*(a+b*Complex.log (c*t^j)))*(d*(b*((j:ℂ)/t)))) t := by
  rcases guard with rfl | hg
  · simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  by_cases hj : j=0
  · subst j
    simpa using And.intro (hasDerivAt_const t (Complex.sin (d*(a+b*Complex.log c))))
      (hasDerivAt_const t (Complex.cos (d*(a+b*Complex.log c))))
  have ht : t ≠ 0 := by rintro rfl; simp [zero_zpow j hj] at hy
  have hc : c ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨k,hk⟩ := Toolkit.integerFrequency (b*d) hg
  obtain ⟨hs,hd⟩ := Toolkit.trigAt (d*a) (d*b) _ k (by simpa [mul_comm d b] using hk) hy
  have hM := (hasDerivAt_zpow j t (Or.inl ht)).const_mul c
  have algebra (z : ℂ) : z * (d*b/(c*t^j)) * (c*((j:ℂ)*t^(j-1))) = z*(d*(b*((j:ℂ)/t))) := by
    rw [zpow_sub_one₀ ht]
    field_simp [hc,ht,zpow_ne_zero j ht]
  simp only [mul_add,mul_assoc] at *
  constructor
  · exact (hs.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (Complex.cos _))
  · exact (hd.comp t hM).congr_deriv (by simpa only [mul_assoc] using algebra (-Complex.sin _))

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem nextPower (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem scaledSlope (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

def rule13_powerSinLogNondegeneratePeriodicLogPhase : CRule := { rule13_powerSinLogNondegenerate with
  id := rule13_powerSinLogNondegenerate.id ++ "_periodic_log_phase"
  conditions := rule13_powerSinLogNondegenerate.conditions ++ [noMonodromy] }

theorem rule13_powerSinLogNondegeneratePeriodicLogPhase_complex : rule13_powerSinLogNondegeneratePeriodicLogPhase.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule13_powerSinLogNondegeneratePeriodicLogPhase.conditions rule13_powerSinLogNondegenerate.body rule13_powerSinLogNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rule13_powerSinLogNondegenerate.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [rule13_powerSinLogNondegeneratePeriodicLogPhase, hg])
  have hg := guards noMonodromy (by simp [rule13_powerSinLogNondegeneratePeriodicLogPhase])
  simp [noMonodromy,Cond.Holds,Defined,eval,Interp.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule13_powerSinLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := scaledSlope _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.complex (Function.update env "x" w) rule13_powerSinLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule13_powerSinLogNondegenerate, eval, Interp.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hMd,hNd⟩ := trigMonomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.complex (Function.update env "x" t) rule13_powerSinLogNondegenerate.body = (env "e" * t) ^ k * Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rule13_powerSinLogNondegenerate, eval, Interp.complex, hk_m, hk_n]
    rw [hEF, nextPower _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℂ) + C + S * env "b" * env "d" * (j : ℂ))) * hZ + (Em * S) * hU

def rule14_powerCosLogNondegeneratePeriodicLogPhase : CRule := { rule14_powerCosLogNondegenerate with
  id := rule14_powerCosLogNondegenerate.id ++ "_periodic_log_phase"
  conditions := rule14_powerCosLogNondegenerate.conditions ++ [noMonodromy] }

theorem rule14_powerCosLogNondegeneratePeriodicLogPhase_complex : rule14_powerCosLogNondegeneratePeriodicLogPhase.Holds .complex := by
  show AntiderivHoldsUnder Interp.complex "x" rule14_powerCosLogNondegeneratePeriodicLogPhase.conditions rule14_powerCosLogNondegenerate.body rule14_powerCosLogNondegenerate.result
  intro env guards t hF
  have hc : ∀ g ∈ rule14_powerCosLogNondegenerate.conditions, g.Holds Interp.complex env := fun g hg => guards g (by simp [rule14_powerCosLogNondegeneratePeriodicLogPhase, hg])
  have hg := guards noMonodromy (by simp [rule14_powerCosLogNondegeneratePeriodicLogPhase])
  simp [noMonodromy,Cond.Holds,Defined,eval,Interp.complex] at hg
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule14_powerCosLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.complex, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m] at h
  have h_m : env "m" = (k : ℂ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℂ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hk_n, e1, h2, hm1, hN0]
    grind
  · have hw := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.complex, hk_m, hk_n, hm1] at hw
    have hpos : env "c" * t ^ j ≠ 0 := by
      rw [mul_ne_zero_iff]; tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        exact mul_ne_zero h'.1 h'.2
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hZ := scaledSlope _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.complex (Function.update env "x" w) rule14_powerCosLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Complex.cos (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Complex.sin (env "d" * (env "a" + (env "b" * Complex.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule14_powerCosLogNondegenerate, eval, Interp.complex, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have guard : j=0 ∨ Complex.exp (2*(Real.pi:ℂ)*(env "b"*env "d"))=1 := by
      rcases hg with h | h
      · exact Or.inl (by exact_mod_cast (h.symm.trans h_n).symm)
      · exact Or.inr h
    obtain ⟨hNd,hMd⟩ := trigMonomial (env "a") (env "b") (env "c") (env "d") t j hpos guard
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.complex (Function.update env "x" t) rule14_powerCosLogNondegenerate.body = (env "e" * t) ^ k * Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) := by
      simp [rule14_powerCosLogNondegenerate, eval, Interp.complex, hk_m, hk_n]
    rw [hEF, nextPower _ _ hY0]
    generalize Complex.sin (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = S
    generalize Complex.cos (env "d" * (env "a" + env "b" * Complex.log (env "c" * t ^ j))) = C
    generalize (j : ℂ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℂ) - S * (k : ℂ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem bx : ("b" : String) ≠ "x" := by decide

theorem dx : ("d" : String) ≠ "x" := by decide

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

theorem rule1_real : rule1.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule1.conditions rule1.body rule1.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1, Defined, eval, Interp.real, Toolkit.nx, hk] at h
  have hn : env "n" = k := (intValue?_eq _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rule1, Defined, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]
  have hDG : ∀ w, Defined Interp.real (Function.update env "x" w) rule1.body →
      Defined Interp.real (Function.update env "x" w) rule1.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rule1, Defined, eval, Interp.real, bx, Toolkit.cx, dx, Toolkit.nx, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one,
      hK]
    exact h
  have hE : ∀ w, eval Interp.real (Function.update env "x" w) rule1.result =
      w * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        -1 * env "b" * env "d" * env "n" * w *
          Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rule1, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
  have hEF : eval Interp.real (Function.update env "x" t) rule1.body =
      Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rule1, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.sin).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (-1 * env "b" * env "d" * env "n")).mul
      hU.cos).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

theorem rule2_real : rule2.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule2.conditions rule2.body rule2.result
  intro env _ t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2, Defined, eval, Interp.real, Toolkit.nx, hk] at h
  have hn : env "n" = k := (intValue?_eq _ _).1 hk
  have hK : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1 ≠ 0 := by positivity
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2.body ↔
      (k < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ k := by
    intro w
    simp [rule2, Defined, eval, Interp.real, Toolkit.cx, Toolkit.nx, hk]
  have hDG : ∀ w, Defined Interp.real (Function.update env "x" w) rule2.body →
      Defined Interp.real (Function.update env "x" w) rule2.result := by
    intro w hw
    have h := (hD w).1 hw
    simp [rule2, Defined, eval, Interp.real, bx, Toolkit.cx, dx, Toolkit.nx, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one,
      hK]
    exact h
  have hE : ∀ w, eval Interp.real (Function.update env "x" w) rule2.result =
      w * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ +
        env "b" * env "d" * env "n" * w *
          Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ k))) *
          (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹ := by
    intro w
    simp [rule2, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one]
  have hEF : eval Interp.real (Function.update env "x" t) rule2.body =
      Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ k))) := by
    simp [rule2, eval, Interp.real, S1_1_1_1.ax, bx, Toolkit.cx, dx, Toolkit.nx, hk]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w hw
  · obtain ⟨hk0, hpos⟩ := (hD t).1 hF.self_of_nhds
    have hne : t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hk0 h)
      · exact Or.inr (by omega)
    rw [hEF, funext hE]
    have hlog := ((hasDerivAt_zpow k t hne).const_mul (env "c")).log hpos.ne'
    have hU := ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have h1 := ((hasDerivAt_id' t).mul hU.cos).mul_const
      (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    have h2 := (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "n")).mul
      hU.sin).mul_const (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 + 1)⁻¹
    refine (h1.add h2).congr_deriv ?_
    rw [hn] at hK ⊢
    rcases eq_or_ne k 0 with rfl | hk1
    · simp
    · have ht : t ≠ 0 := by
        rcases hne with h | h
        · exact h
        · intro h0
          subst h0
          rw [zero_zpow k hk1, mul_zero] at hpos
          exact lt_irrefl 0 hpos
      have hc : env "c" ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      have hz : t ^ k ≠ 0 := zpow_ne_zero k ht
      rw [zpow_sub_one₀ ht]
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology

theorem integration_csin_pi_I : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

/-- **Counterexample** over ℂ to `∫ sin(d (a + b log(c xⁿ)))`, at `a = 0`,
`b = c = d = n = 1` and `x = -1`. -/
theorem rule1_counterexample_complex : ¬ rule1.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule1.conditions rule1.body rule1.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined Interp.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rule1.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule1, Defined, eval, Interp.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (by simp [rule1, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_two]) (-1) hF).2.continuousAt
  apply Toolkit.not_continuous_clog (fun w l => w * Complex.sin l * 2⁻¹ - w * Complex.cos l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply integration_csin_pi_I
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rule1, eval, Interp.complex, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  ring

/-- **Counterexample** over ℂ to `∫ cos(d (a + b log(c xⁿ)))`, at the same
point. -/
theorem rule2_counterexample_complex : ¬ rule2.Holds .complex := by
  show ¬ AntiderivHoldsUnder Interp.complex "x" rule2.conditions rule2.body rule2.result
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined Interp.complex
      (Function.update (fun s => if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0) "x" v)
      rule2.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule2, Defined, eval, Interp.complex, Toolkit.intValue_one, hv]
  have hc := (h _ (by simp [rule2, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_two]) (-1) hF).2.continuousAt
  apply Toolkit.not_continuous_clog (fun w l => w * Complex.cos l * 2⁻¹ + w * Complex.sin l * 2⁻¹)
    (by fun_prop) (by
      intro h
      apply integration_csin_pi_I
      simp [Complex.sin_neg, Complex.cos_neg] at h
      linear_combination -h)
  convert hc using 1
  funext w
  simp [rule2, eval, Interp.complex, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule14_powerCosLogNondegenerate_real : rule14_powerCosLogNondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule14_powerCosLogNondegenerate.conditions rule14_powerCosLogNondegenerate.body rule14_powerCosLogNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule14_powerCosLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rule14_powerCosLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_div_of_log_monomial _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule14_powerCosLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((env "b" * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule14_powerCosLogNondegenerate, eval, Interp.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hT
    have hNd := (Real.hasDerivAt_sin _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.real (Function.update env "x" t) rule14_powerCosLogNondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rule14_powerCosLogNondegenerate, eval, Interp.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * env "b" * env "d" * (j : ℝ) - S * (k : ℝ) - S)) * hZ + (C * Em) * hU

end

section
open OSR OSR.Calculus

/-- integration.power_cos_log_nondegenerate_periodic_log_phase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule14_powerCosLogNondegeneratePeriodicLogPhase_real : rule14_powerCosLogNondegeneratePeriodicLogPhase.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule14_powerCosLogNondegeneratePeriodicLogPhase.conditions rule14_powerCosLogNondegeneratePeriodicLogPhase.body rule14_powerCosLogNondegeneratePeriodicLogPhase.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" rule14_powerCosLogNondegenerate.conditions rule14_powerCosLogNondegenerate.body rule14_powerCosLogNondegenerate.result from rule14_powerCosLogNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rule13_powerSinLogNondegenerate_real : rule13_powerSinLogNondegenerate.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule13_powerSinLogNondegenerate.conditions rule13_powerSinLogNondegenerate.body rule13_powerSinLogNondegenerate.result
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule13_powerSinLogNondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hN0
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hm1, hk_m, hk_n] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hk_n
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hk_n, e1, h2, hm1, hN0]
    exact ⟨fun h => hw.1 (by omega), hw.2.1, hw.2.2⟩
  · have hw := hF.self_of_nhds
    simp [rule13_powerSinLogNondegenerate, Defined, eval, Interp.real, hk_m, hk_n, hm1] at hw
    have hpos : 0 < env "c" * t ^ j := by first | exact hw.2.2 | exact hw.2 | tauto
    have hY0 : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left
        have h' := hw.1 h
        first | exact h' | exact mul_ne_zero h'.1 h'.2 | tauto
      · right; omega
    have hY1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hY0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hL := Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ := Toolkit.mul_div_of_log_monomial _ t j hpos
    set W := (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2)))⁻¹ with hW_def
    have hU : (((((env "b" ^ 2 * env "d" ^ 2) * env "e") * env "n" ^ 2) + (env "e" * (env "m" + 1) ^ 2))) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ (by simpa using hN0)
    have hfun : (fun w => eval Interp.real (Function.update env "x" w) rule13_powerSinLogNondegenerate.result) =
        fun w => (((((env "m" + 1) * (env "e" * w) ^ (k + 1)) * Real.sin (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W) + (((((((-1) * env "b") * env "d") * env "n") * (env "e" * w) ^ (k + 1)) * Real.cos (env "d" * (env "a" + (env "b" * Real.log (env "c" * w ^ j))))) * W)) := by
      funext w
      simp [rule13_powerSinLogNondegenerate, eval, Interp.real, hk_n, e1, h2, hm1, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hY := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hY1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hT : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hL.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hT
    have hNd := (Real.hasDerivAt_cos _).comp t hT
    refine ((((hY.const_mul _).mul hMd).mul_const _).add (((hY.const_mul _).mul hNd).mul_const _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEF : eval Interp.real (Function.update env "x" t) rule13_powerSinLogNondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      simp [rule13_powerSinLogNondegenerate, eval, Interp.real, hk_m, hk_n]
    rw [hEF, Toolkit.real_zpow_succ_of _ _ hY0]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (Em * W * env "b" * env "d" * env "e" * (C * (k : ℝ) + C + S * env "b" * env "d" * (j : ℝ))) * hZ + (Em * S) * hU

end

section
open OSR OSR.Calculus

/-- integration.power_sin_log_nondegenerate_periodic_log_phase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rule13_powerSinLogNondegeneratePeriodicLogPhase_real : rule13_powerSinLogNondegeneratePeriodicLogPhase.Holds .real := by
  show AntiderivHoldsUnder Interp.real "x" rule13_powerSinLogNondegeneratePeriodicLogPhase.conditions rule13_powerSinLogNondegeneratePeriodicLogPhase.body rule13_powerSinLogNondegeneratePeriodicLogPhase.result
  intro env hc t hF
  exact (show AntiderivHoldsUnder Interp.real "x" rule13_powerSinLogNondegenerate.conditions rule13_powerSinLogNondegenerate.body rule13_powerSinLogNondegenerate.result from rule13_powerSinLogNondegenerate_real) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- rubi_4_7_8_r13 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rule15_nondegenerate : CRule where
  id := "integration.rubi_4_7_8_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9054
  description := "rubi_4_7_8_r13 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:13" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#13"

/-- rubi_4_7_8_r14 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked) -/
def rule16_nondegenerate : CRule where
  id := "integration.rubi_4_7_8_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sin (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cos (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9072
  description := "rubi_4_7_8_r14 with NeQ[Add[Multiply[Power[b, 2], Power[d, 2], e, Power[n, 2], Power[p, 2]], Multiply[e, Power[Add[m, 1], 2]]], 0] (numerically checked)"
  provenance := migrated "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:14" "4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p.m#14"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem integrationRec27_csin_pi_I : Complex.sin (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.sin_mul_I, ← Complex.ofReal_sinh]
  exact mul_ne_zero (by exact_mod_cast (Real.sinh_pos_iff.2 Real.pi_pos).ne') Complex.I_ne_zero

theorem ccos_pi_I : Complex.cos (Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh]
  exact_mod_cast (Real.cosh_pos Real.pi).ne'

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand sin²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem sinPowLog_counterexample_complex). -/
theorem rule3_counterexample_complex : ¬ rule3.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule3.conditions rule3.body rule3.result
    rule3.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rule3.integrals.lookup h).map
        (eval Interp.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_antiderivRecHolds_discont (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rule3, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule3, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval Interp.complex (recEnv (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rule3.integrals.map (·.1)) Φ "x" v) rule3.result) = fun w => (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rule3, eval, recEnv, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuous_clog_add (fun w l => w * Complex.sin l ^ 2 * (2 ^ 2 + 1)⁻¹ - 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero ccos_pi_I integrationRec27_csin_pi_I; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

/-- complex: counterexample at the branch cut of the principal logarithm: at p = 2, b = c = d = n = 1, a = 0 the integrand cos²(log x) is defined near x = -1, but the result jumps by 4 cos(π i) sin(π i)/5 ≠ 0 across the cut (Lean theorem cosPowLog_counterexample_complex). -/
theorem rule4_counterexample_complex : ¬ rule4.Holds .complex := by
  show ¬ AntiderivRecHolds Interp.complex "x" rule4.conditions rule4.body rule4.result
    rule4.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rule4.integrals.lookup h).map
        (eval Interp.complex (Function.update (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_antiderivRecHolds_discont (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rule4, Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rule4, Defined, eval, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval Interp.complex (recEnv (fun s => if s = "p" then 2 else if s = "b" ∨ s = "c" ∨ s = "d" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rule4.integrals.map (·.1)) Φ "x" v) rule4.result) = fun w => (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) w (Complex.log w) + (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) w := by
      funext w
      simp [rule4, eval, recEnv, Interp.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuous_clog_add (fun w l => w * Complex.cos l ^ 2 * (2 ^ 2 + 1)⁻¹ + 2 * w * Complex.cos l * Complex.sin l * (2 ^ 2 + 1)⁻¹) (by fun_prop) (by intro h; apply mul_ne_zero ccos_pi_I integrationRec27_csin_pi_I; simp [Complex.sin_neg, Complex.cos_neg] at h; linear_combination (-5 / 4 : ℂ) * h)
      (fun w => 2 * (2 + -1) * (2 ^ 2 + 1)⁻¹ * Φ "I1" w) (by simp only [hΦd]; fun_prop)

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

/-- `∫ sin(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rule3_real : rule3.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3.conditions rule3.body
    rule3.result rule3.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rule3])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rule3])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgp
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3, Defined, eval, Interp.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.iv_val hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rule3, Defined, eval, Interp.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rule3, Defined, eval, Interp.real, recEnv, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.sin (U t)) (Or.inr (by omega))).comp t hS
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hC).mul
        hSp1).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rule3, eval, recEnv, Interp.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rule3, eval, Interp.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_div_of_log_monomial _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.iv_val hkn, Toolkit.iv_val hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(S ^ (j + 2))) * hI +
        (-J * (q * X * S ^ (j + 1) * C + X ^ 2 * n * q * S ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * C ^ 2 * S ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * S ^ j) * hpy

/-- `∫ cos(d (a + b log(c xⁿ)))^p` reduces to `p - 2`, for an integer `p ≥ 2`, over ℝ. -/
theorem rule4_real : rule4.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4.conditions rule4.body
    rule4.result rule4.integrals
  intro env hc t hF
  have hgp := hc (.gt (.var "p") (.int 1)) (by simp [rule4])
  have hK := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
    (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1))
    (.int 0)) (by simp [rule4])
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  simp only [Cond.Holds, Defined, eval, Interp.real, true_and] at hgp
  simp [Cond.Holds, Defined, eval, Interp.real, h2] at hK
  rcases hkp : intValue? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4, Defined, eval, Interp.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4, Defined, eval, Interp.real, hkn] at h
  have hp : 1 < p := by rw [Toolkit.iv_val hkp] at hgp; exact_mod_cast hgp
  have hp1 : intValue? (env "p" + -1) = some (p - 1) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hp2 : intValue? (env "p" + -2) = some (p - 2) :=
    (intValue?_eq _ _).2 (by rw [Toolkit.iv_val hkp]; push_cast; ring)
  have hpn : ¬ p < 0 := by omega
  have hp1n : ¬ p - 1 < 0 := by omega
  have hp2n : ¬ p - 2 < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule4.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rule4, Defined, eval, Interp.real, hkn, hkp, hpn] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [Defined, eval, Interp.real, hkn, hp2, hp2n]
    exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rule4, Defined, eval, Interp.real, recEnv, hkn, hkp, hpn, hp1, hp1n, h2, hm1, hK]
    try exact ⟨h1, h1'⟩
  · simp only [rule4, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set U : ℝ → ℝ := fun w => env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ n)) with hUdef
    have hU : HasDerivAt U (env "d" * (env "b" * ((n : ℝ) / t))) t :=
      (((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _).const_mul _
    have hS : HasDerivAt (fun w => Real.sin (U w)) (Real.cos (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_sin _).comp t hU
    have hC : HasDerivAt (fun w => Real.cos (U w)) (-Real.sin (U t) * (env "d" * (env "b" * ((n : ℝ) / t)))) t :=
      (Real.hasDerivAt_cos _).comp t hU
    have hSp := (hasDerivAt_zpow p (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    have hSp1 := (hasDerivAt_zpow (p - 1) (Real.cos (U t)) (Or.inr (by omega))).comp t hC
    set K := env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 with hKdef
    have key := ((((hasDerivAt_id t).mul hSp).mul_const K⁻¹).add
      (((((hasDerivAt_id t).const_mul (env "b" * env "d" * env "n" * env "p")).mul hSp1).mul
        hS).mul_const K⁻¹)).add
      (hΦ.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * K⁻¹))
    convert key using 1
    · funext w
      simp [rule4, eval, recEnv, Interp.real, hkn, hkp, hp1, h2, hm1, hUdef, hKdef]
    · simp [rule4, eval, Interp.real, hkn, hkp, hp2, h2, hm1, hUdef, hKdef]
      have e1 := Toolkit.mul_div_of_log_monomial _ t n hc0
      have hKne : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + 1 ≠ 0 := hK
      have hI := mul_inv_cancel₀ hKne
      rw [Toolkit.iv_val hkn, Toolkit.iv_val hkp] at hI ⊢
      generalize ((env "b" ^ 2 * env "d" ^ 2 * (n : ℝ) ^ 2 * (p : ℝ) ^ 2 + 1)⁻¹) = J at hI ⊢
      have hpy := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n)))
      generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = S at hpy ⊢
      generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ n))) = C at hpy ⊢
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (j : ℤ) + 2 := ⟨(p - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 2 : ℕ) : ℤ) - 2 = (j : ℤ) by push_cast; ring] at *
      simp only [zpow_natCast] at *
      push_cast at *
      set X := env "d" * env "b"
      set q : ℝ := (j : ℝ) + 2
      linear_combination (-(C ^ (j + 2))) * hI +
        (-J * (-(q * X * C ^ (j + 1) * S) + X ^ 2 * n * q * C ^ (j + 2) -
          X ^ 2 * n * q * (q - 1) * S ^ 2 * C ^ j)) * e1 +
        (J * X ^ 2 * n ^ 2 * q * (q - 1) * C ^ j) * hpy

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.8 #13** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m sin(d (a + b log (c xⁿ)))^p`. -/
theorem rule15_nondegenerate_real : rule15_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
    rule15_nondegenerate.result rule15_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule15_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rule15_nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq _ _).1 hkp
  have hq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : Interp.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule15_nondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, Interp.real, hkm, hkn, ep2, ep2', hq2]
    first | exact hw' | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule15_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [rule15_nondegenerate, Defined, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rule15_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkn, ep2, ep2']
    have hEF : eval Interp.real (Function.update env "x" t) rule15_nondegenerate.body = (env "e" * t) ^ k * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rule15_nondegenerate, eval, Interp.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval Interp.real (recEnv env (rule15_nondegenerate.integrals.map (·.1)) Φ "x" w) rule15_nondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (-1 * env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rule15_nondegenerate, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := Toolkit.mul_div_of_log_monomial _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_sin _).comp t hu
    have hNd := (Real.hasDerivAt_cos _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (-1 * env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := Toolkit.zpow_add_one_of _ _ hEt
    have hM0 : Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (-Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) - C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(S^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

/-- **4.7.8 #14** with `b² d² n² p² + (m + 1)² ≠ 0`, `e ≠ 0` and `p > 1`, over ℝ: the
reduction of `(e x)^m cos(d (a + b log (c xⁿ)))^p`. -/
theorem rule16_nondegenerate_real : rule16_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
    rule16_nondegenerate.result rule16_nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
  have hW0 : env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int 0)) (by simp [rule16_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have hW1 : env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.var "e") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rule16_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, h2] using h
  have he0 : env "e" ≠ 0 := by
    intro h; apply hW1; rw [h]; ring
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rule16_nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  rcases hkp : intValue? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq _ _).1 hkm
  have h_n : env "n" = (j : ℝ) := (intValue?_eq _ _).1 hkn
  have h_p : env "p" = (q : ℝ) := (intValue?_eq _ _).1 hkp
  have hq : 1 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : Interp.real.lt ((((1 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (Interp.real_lt_rat _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (q - 1) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : intValue? (env "p" + -1 * 2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : intValue? (env "p" + -2) = some (q - 2) := (intValue?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule16_nondegenerate.body →
      (k < 0 → ¬env "e" * w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.1.2.2⟩ | exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule16_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [Defined, eval, Interp.real, hkm, hkn, ep2, ep2', hq2]
    first | exact hw' | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hw' := hw
    simp [rule16_nondegenerate, Defined, eval, Interp.real, hkm, hkn, hkp, hq0] at hw'
    simp [rule16_nondegenerate, Defined, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hq0, hq1]
    obtain ⟨hE, hpos⟩ := hD w hw
    refine ⟨⟨⟨fun h => ?_, fun h hw0 => ?_, hpos⟩, hW1⟩, hW0⟩
    · have h' := hE (by omega)
      exact ⟨fun h0 => h' (by rw [h0]; ring), fun h0 => h' (by rw [h0]; ring)⟩
    · rw [hw0, zero_zpow j (by omega), mul_zero] at hpos
      exact lt_irrefl 0 hpos
  · simp only [rule16_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hE, hpos⟩ := hD t hF.self_of_nhds
    have hEt : env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE h)
      · exact Or.inr (by omega)
    have hEt1 : env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hEt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, hkn, ep2, ep2']
    have hEF : eval Interp.real (Function.update env "x" t) rule16_nondegenerate.body = (env "e" * t) ^ k * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q := by
      simp [rule16_nondegenerate, eval, Interp.real, hkm, hkn, hkp]
    set W1 := (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2)⁻¹ with hW1_def
    set W0 := (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2)⁻¹ with hW0_def
    have hU1 : (env "b" ^ 2 * env "d" ^ 2 * env "e" * env "n" ^ 2 * env "p" ^ 2 + env "e" * (env "m" + 1) ^ 2) * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hU0 : (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" ^ 2 + (env "m" + 1) ^ 2) * W0 = 1 := by rw [hW0_def]; exact mul_inv_cancel₀ hW0
    have hfun : (fun w => eval Interp.real (recEnv env (rule16_nondegenerate.integrals.map (·.1)) Φ "x" w) rule16_nondegenerate.result) =
        fun w => (env "m" + 1) * (env "e" * w) ^ (k + 1) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ q * W1 +
          (env "b" * env "d" * env "n" * env "p") * (env "e" * w) ^ (k + 1) * Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j))) ^ (q - 1) * W1 +
          env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0 * Φ "I1" w := by
      funext w
      simp [rule16_nondegenerate, eval, Interp.real, recEnv, hkm, hkn, hkp, e1, ep1, ep1', h2, hm1, hW1_def, hW0_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlog : HasDerivAt (fun w => Real.log (env "c" * w ^ j)) ((j : ℝ) / t) t :=
      Toolkit.hasDerivAt_log_monomial _ t j hpos
    have hZ : t * ((j : ℝ) / t) = j := Toolkit.mul_div_of_log_monomial _ t j hpos
    have hu : HasDerivAt (fun w => (env "d" * (env "a" + env "b" * Real.log (env "c" * w ^ j)))) (env "d" * (env "b" * ((j : ℝ) / t))) t :=
      ((hlog.const_mul (env "b")).const_add (env "a")).const_mul (env "d")
    have hMd := (Real.hasDerivAt_cos _).comp t hu
    have hNd := (Real.hasDerivAt_sin _).comp t hu
    have hY : HasDerivAt (fun w => (env "e" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "e" * t) ^ (k + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hEt1) ((hasDerivAt_id' t).const_mul (env "e"))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine (((((hY.const_mul (env "m" + 1)).mul hMq).mul_const W1).add ((((hY.const_mul (env "b" * env "d" * env "n" * env "p")).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul (env "b" ^ 2 * env "d" ^ 2 * env "n" ^ 2 * env "p" * (env "p" + -1) * W0))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have hY1 : (env "e" * t) ^ (k + 1) = (env "e" * t) ^ k * (env "e" * t) := Toolkit.zpow_add_one_of _ _ hEt
    have hM0 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ q = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 1) = Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) * Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hY1, hM0, hM1]
    have hpt := Real.sin_sq_add_cos_sq (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j)))
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) ^ (q - 2) = R
    generalize Real.sin (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = S at hpt ⊢
    generalize Real.cos (env "d" * (env "a" + env "b" * Real.log (env "c" * t ^ j))) = C at hpt ⊢
    generalize (j : ℝ) / t = Z at hZ ⊢
    generalize (env "e" * t) ^ k = Em
    clear_value W1 W0
    simp only [h_m, h_n, h_p] at hU1 hU0 ⊢
    push_cast
    linear_combination (Em*R*W1*env "b"*env "d"*env "e"*(q : ℝ)*(C^2*env "b"*env "d"*(j : ℝ) - C*S*(k : ℝ) - C*S - S^2*env "b"*env "d"*(j : ℝ)*(q : ℝ) + S^2*env "b"*env "d"*(j : ℝ))) * hZ + (-Em*R*W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ)*((q : ℝ) - 1)) * hpt + (Em*R*(C^2 + W0*env "b"^2*env "d"^2*(j : ℝ)^2*(q : ℝ) + W0*(k : ℝ)^2 + 2*W0*(k : ℝ) + W0 - 1)) * hU1 + (-Em*R*(W1*env "b"^2*env "d"^2*env "e"*(j : ℝ)^2*(q : ℝ) + W1*env "e"*(k : ℝ)^2 + 2*W1*env "e"*(k : ℝ) + W1*env "e" - 1)) * hU0

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.8 #13: lowering `p` by 2. -/
theorem rubi478r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions
      rule15_nondegenerate.body rule15_nondegenerate.result
      rule15_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule15_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.sin (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p / (I.sin (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
  rubi478r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

/-- 4.7.8 #14: lowering `p` by 2. -/
theorem rubi478r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (lc : LogCalc I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions
      rule16_nondegenerate.body rule16_nondegenerate.result
      rule16_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule16_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d * (a + b * I.ln (c * P.pow x n)))) (p + (-1)) :=
    hb4.mono fun x h => K.defined_of_eq (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hb4.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp' (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sin _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp' (f := fun v => I.cos (d * (a + b * I.ln (c * P.pow v n)))) hd3.self_of_nhds
    (chain (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cos _)
    ((((chain (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    1 := by
    rw [K.pow_shift hb40 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp2 : P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p / (I.cos (d * (a + b * I.ln (c * P.pow t n)))) ^
    2 := by
    rw [K.pow_shift hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_shift hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.sq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.sin (d * (a + b * I.ln (c * P.pow t n))) = sn1 at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow t n))) = cs1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
  rubi478r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real LogCalc.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (real_root_ne (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨real_root_ne (by nlinarith), real_root_ne (by nlinarith)⟩
              | exact Or.inl (real_pow_ne _ (by nlinarith))
              | positivity))

end

/-! Substitutions `y = c x ^ n` and `y = ln (c x ^ n)` with a factor -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule11_fractional_real : CRule.HoldsF rule11 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule12_fractional_real : CRule.HoldsF rule12 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x
  := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real (value_ne_zero (e := .var "c") (hc _
  (List.mem_of_getElem? (i := 3) rfl))) (value_ne_zero (e := .var "n") (hc _ (List.mem_of_getElem?
  (i := 4) rfl))) (by decide) (by decide)⟩) (fun _ h => h) (by decide) fun _ _ hv hl => (.pow
  (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv
  _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide))

theorem rule23_fractional_real : CRule.HoldsF rule23 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

theorem rule24_fractional_real : CRule.HoldsF rule24 .real :=
  Weight.power PowerCalc.real LogPower.real PowerAlg.real (x := "x") (N := "I1") (c₀ := "c") (n₀ :=
  "n") (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow
  (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerCalc.real
  (value_ne_zero (e := .var "e") (hc _ (List.mem_of_getElem? (i := 1) rfl))) (value_ne_zero (e :=
  .var "c") (hc _ (List.mem_of_getElem? (i := 5) rfl))) (value_ne_zero (e := .var "n") (hc _
  (List.mem_of_getElem? (i := 6) rfl))) (by decide) (by decide) (by decide) (by decide) (by decide)
  (by decide)⟩) (fun _ h => h.2) (by decide) fun _ _ hv hl => (.pow (.app1 _ (.app2 _ (.var (hv _
  (by decide))) (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide))) hl)))) (.var
  (hv _ (by decide))) (by decide))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r :=
      I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_shift (n :=
      k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_shift
      (n := k1) (L.pow.ne_zero _ _ H4) 1 (-2) (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d *
      (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, hp2.1⟩, H1⟩, ⟨⟨H2, H3⟩, ⟨H2, H3⟩, hp3.1⟩, H1⟩, H1⟩,
      fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_relation ((-(I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2
      * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize X3 ^ k1 = X4 at *
  generalize I.cos (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r :=
      I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_shift (n :=
      k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp4 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_shift
      (n := k1) (L.pow.ne_zero _ _ H4) 1 (-2) (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d *
      (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp6 := L.int_pow (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, hp2.1⟩, H1⟩, ⟨⟨⟨H2, H3⟩, hp3.1⟩, H2, H3⟩, H1⟩, H1⟩,
      fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl, fun _ => FnDeriv.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_relation ((-(I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2
      * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize X3 ^ k1 = X4 at *
  generalize I.sin (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule1_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions rule1.body rule1.result rule1.integrals := by
  refine L.reduction (derivative% rule1) rfl (by decide) fun env hc x hF => ?_
  simp only [rule1, OSR.Rubi.S4_7_8.Helpers.sin, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add,
      OSR.Toolkit.Statements.Helpers.integration_mul, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Toolkit.Statements.Helpers.integration_inv, OSR.Rubi.S4_7_8.Helpers.trigDen,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Rubi.S4_7_8.Helpers.cos,
      OSR.Toolkit.Statements.Helpers.logLinear, OSR.Toolkit.Statements.Helpers.integration_sq,
      OSR.Toolkit.Statements.Helpers.logCxn, OSR.Toolkit.Statements.Helpers.integration_ln, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨H2, H3⟩, H1⟩, ⟨H2, H3⟩, H1⟩, fun _ => FnDeriv.ln lc H3 rfl,
      fun _ => FnDeriv.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize I.cos (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule1_fractional_real : rule1.HoldsF .real := (rule1_reduction Laws.real .real).noIntegrals

theorem rule2_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions rule2.body rule2.result rule2.integrals := by
  refine L.reduction (derivative% rule2) rfl (by decide) fun env hc x hF => ?_
  simp only [rule2, OSR.Rubi.S4_7_8.Helpers.cos, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add,
      OSR.Toolkit.Statements.Helpers.integration_mul, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Toolkit.Statements.Helpers.integration_inv, OSR.Rubi.S4_7_8.Helpers.trigDen,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Rubi.S4_7_8.Helpers.sin,
      OSR.Toolkit.Statements.Helpers.logLinear, OSR.Toolkit.Statements.Helpers.integration_sq,
      OSR.Toolkit.Statements.Helpers.logCxn, OSR.Toolkit.Statements.Helpers.integration_ln, Conds,
      CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨H2, H3⟩, H1⟩, ⟨H2, H3⟩, H1⟩, fun _ => FnDeriv.ln lc H3 rfl,
      fun _ => FnDeriv.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize I.sin (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule2_fractional_real : rule2.HoldsF .real := (rule2_reduction Laws.real .real).noIntegrals

theorem rule13_powerSinLog_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule13_powerSinLog.conditions rule13_powerSinLog.body
        rule13_powerSinLog.result rule13_powerSinLog.integrals := by
  refine L.reduction (derivative% rule13_powerSinLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13_powerSinLog, OSR.Toolkit.Statements.Helpers.integration_mul,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Rubi.S4_7_8.Helpers.sin, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add, OSR.Toolkit.Statements.Helpers.succ,
      OSR.Rubi.S4_7_8.Helpers.ex1, OSR.Toolkit.Statements.Helpers.integration_inv,
      OSR.Rubi.S4_7_8.Helpers.powTrigDen, OSR.Rubi.S4_7_8.Helpers.cos,
      OSR.Rubi.S4_7_8.Helpers.powTrigCond, OSR.Toolkit.Statements.Helpers.logLinear,
      OSR.Toolkit.Statements.Helpers.integration_sq, OSR.Toolkit.Statements.Helpers.logCxn,
      OSR.Toolkit.Statements.Helpers.integration_ln, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = e *
        (b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H9, H10⟩, hn2⟩, ⟨hp1.1, H9, H10⟩, hn2⟩, fun _ => FnDeriv.ln lc H10 rfl,
      fun _ => FnDeriv.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.sin (d * (a + b * X3)) = X4 at *
  generalize I.cos (d * (a + b * X3)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule13_powerSinLog_fractional_real : rule13_powerSinLog.HoldsF .real :=
    (rule13_powerSinLog_reduction Laws.real .real).noIntegrals

theorem rule14_powerCosLog_reduction [CharZero 𝕜] (L : Laws I P) (lc : LogCalc I) :
    AntiderivRecHoldsF I P "x" rule14_powerCosLog.conditions rule14_powerCosLog.body
        rule14_powerCosLog.result rule14_powerCosLog.integrals := by
  refine L.reduction (derivative% rule14_powerCosLog) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14_powerCosLog, OSR.Toolkit.Statements.Helpers.integration_mul,
      OSR.Toolkit.Statements.Helpers.integration_v, OSR.Toolkit.Statements.Helpers.integration_x,
      OSR.Rubi.S4_7_8.Helpers.cos, OSR.Rubi.S4_7_8.Helpers.trigArg,
      OSR.Toolkit.Statements.Helpers.integration_add, OSR.Toolkit.Statements.Helpers.succ,
      OSR.Rubi.S4_7_8.Helpers.ex1, OSR.Toolkit.Statements.Helpers.integration_inv,
      OSR.Rubi.S4_7_8.Helpers.powTrigDen, OSR.Rubi.S4_7_8.Helpers.sin,
      OSR.Rubi.S4_7_8.Helpers.powTrigCond, OSR.Toolkit.Statements.Helpers.logLinear,
      OSR.Toolkit.Statements.Helpers.integration_sq, OSR.Toolkit.Statements.Helpers.logCxn,
      OSR.Toolkit.Statements.Helpers.integration_ln, Conds, CondVal, Doms, Dom, val, withHoles,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = e *
        (b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H9, H10⟩, hn2⟩, ⟨hp1.1, H9, H10⟩, hn2⟩, fun _ => FnDeriv.ln lc H10 rfl,
      fun _ => FnDeriv.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.cos (d * (a + b * X3)) = X4 at *
  generalize I.sin (d * (a + b * X3)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule14_powerCosLog_fractional_real : rule14_powerCosLog.HoldsF .real :=
    (rule14_powerCosLog_reduction Laws.real .real).noIntegrals

end

end OSR.Rubi.S4_7_8
