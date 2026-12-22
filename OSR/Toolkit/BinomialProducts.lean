module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.ZPow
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
public import Mathlib.Tactic
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Rubi.C1.S1_1_1_1.Stated
public import OSR.Rubi.C1.S1_1_2_2.Stated
public import OSR.Rubi.C1.S1_1_2_4.Stated
public import OSR.Rubi.C1.S1_1_2_5.Stated
public import OSR.Rubi.C1.S1_1_2_7.Stated
public import OSR.Rubi.C1.S1_1_2_9.Stated
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! Lemmas shared by the proofs of the binomial products sections. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.BinomialProducts

section

/-- Derivative of the explicit factor occurring in the four distinct recurrences.
The premises admit zero bases whenever the original powers allow them. -/
theorem primitiveDerivative {a b c d g t : ℝ} {r n p q : ℤ}
    (ht : t ≠ 0 ∨ 0 ≤ n) (hs : r < 0 → g*t ≠ 0)
    (hu : p < 0 → a+b*t^n ≠ 0) (hv : q < 0 → c+d*t^n ≠ 0) :
    HasDerivAt (fun w : ℝ => (g*w)^(r+1) * (a+b*w^n)^(p+1) * (c+d*w^n)^(q+1))
      (g*(g*t)^r*(a+b*t^n)^p*(c+d*t^n)^q *
        (((r:ℝ)+1)*(a+b*t^n)*(c+d*t^n) + (n:ℝ)*t^n *
          (b*((p:ℝ)+1)*(c+d*t^n) + d*((q:ℝ)+1)*(a+b*t^n)))) t := by
  have hS : HasDerivAt (fun w : ℝ => g*w) g t := by simpa using (hasDerivAt_id t).const_mul g
  have hY := hasDerivAt_zpow n t ht
  have hU := (hY.const_mul b).const_add a
  have hV := (hY.const_mul d).const_add c
  have hSp := (hasDerivAt_zpow (r+1) (g*t) (by by_cases h : r < 0 <;> grind)).comp t hS
  have hUp := (hasDerivAt_zpow (p+1) (a+b*t^n) (by by_cases h : p < 0 <;> grind)).comp t hU
  have hVp := (hasDerivAt_zpow (q+1) (c+d*t^n) (by by_cases h : q < 0 <;> grind)).comp t hV
  apply (hSp.mul hUp |>.mul hVp).congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one, Toolkit.real_zpow_add_one_of hs,
    Toolkit.real_zpow_add_one_of hu, Toolkit.real_zpow_add_one_of hv]
  have hpow := Toolkit.intCast_mul_zpow_sub_one_mul t n
  generalize t^(n-1) = T at *
  generalize t^n = Y at *
  generalize (g*t)^r = S
  generalize (a+b*Y)^p = P
  generalize (c+d*Y)^q = Q
  linear_combination g*S*P*Q*(b*((p:ℝ)+1)*(c+d*Y)+d*((q:ℝ)+1)*(a+b*Y))*hpow

end

end OSR.BinomialProducts

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `w^a w^b = w^(a+b)` when `w ≠ 0` or both exponents are nonnegative. -/
theorem zpow_add_of (w : 𝕜) (a b : ℤ) (h : w ≠ 0 ∨ (0 ≤ a ∧ 0 ≤ b)) :
    w ^ a * w ^ b = w ^ (a + b) := by
  rcases h with h | ⟨ha, hb⟩
  · exact (zpow_add₀ h a b).symm
  · lift a to ℕ using ha
    lift b to ℕ using hb
    rw [zpow_natCast, zpow_natCast, ← Int.natCast_add, zpow_natCast, _root_.pow_add]

/-- `(c + d x^(-n))^q = (d + c xⁿ)^q (x^(n q))⁻¹` for `x ≠ 0` or `n = 0`. -/
theorem neg_flip (w c d : 𝕜) (n q : ℤ) (h : w ≠ 0 ∨ n = 0) :
    (c + d * w ^ (-n)) ^ q = (d + c * w ^ n) ^ q * (w ^ (n * q))⁻¹ := by
  rcases h with hw | rfl
  · have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
    have h1 : c + d * w ^ (-n) = (d + c * w ^ n) * (w ^ n)⁻¹ := by
      rw [zpow_neg]; field_simp; ring
    rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  · simp [add_comm]

/-- `(a + b xⁿ)^p = x^(n p) (b + a x^(-n))^p` for `x ≠ 0` or `n = 0`. -/
theorem pos_flip (w a b : 𝕜) (n p : ℤ) (h : w ≠ 0 ∨ n = 0) :
    (a + b * w ^ n) ^ p = w ^ (n * p) * (b + a * w ^ (-n)) ^ p := by
  rcases h with hw | rfl
  · have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
    have h1 : b + a * w ^ (-n) = (a + b * w ^ n) * (w ^ n)⁻¹ := by
      rw [zpow_neg]; field_simp; ring
    have hz : w ^ (n * p) ≠ 0 := zpow_ne_zero _ hw
    rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
    field_simp
  · simp [add_comm]

end

section
open OSR OSR.Calculus Filter Topology

def r1213c29 : CRule where
  id := "integration.release4173_1_2_1_3_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:29"
  x := "x"
  shape := .antiderivRec
  body := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := .var "I1"
  integrals := [("I1",.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")) (.pow (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.pow (.var "x") (.int (3))))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int (0)), .eq (.var "m") (.var "p"), .int (.var "p"), .gt (.int (-1)) (.var "p")]
  priority := 1246
  description := "Combine same-power polynomial factors after cancellation of the interior coefficients."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def lp42AlgebraCounterexample_env0 (s:String) : K := if s="b" then 0 else if s="m" then 3 else 1

end

section
open OSR OSR.Calculus

abbrev determinantGuard := Cond.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
  (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)

def r1123c16 : CRule where
  id := "integration.release4173_1_1_2_3_r16"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:16"
  x := "x"
  shape := .antideriv
  body := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q"))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1)))
  integrals := []
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.int (2)) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (2)))) (.int (1))) (.int (0)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int (1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int (1))))) (.int (0))]
  independent := ["a", "b", "c", "d", "p", "q"]
  priority := 295
  description := "Factor the quadratic integrand using the source coefficient relation."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r1123c18 : CRule where
  id := "integration.release4173_1_1_2_3_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:18"
  x := "x"
  shape := .antideriv
  body := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2)))))
  result := .app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.var "a") (.int (-1)))
  integrals := []
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))))) (.int (0))]
  independent := ["a", "b", "c", "d", "p"]
  priority := 297
  description := "Integrate a quadratic power or reduce it to the printed residual using its source coefficient and exponent constraints."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

omit [CharZero K] in
theorem powerDerivative (a b c d t : K) (j : ℤ)
    (a0 : a≠0) (rel : a*d=b*c*(2*(j:K)+3))
    (active : j<0 → a+b*t^2≠0) :
    HasDerivAt (fun z => c*z*(a+b*z^2)^(j+1)*a⁻¹) ((a+b*t^2)^j*(c+d*t^2)) t := by
  let Q := a+b*t^2
  have within : Q≠0 ∨ 0≤j+1 := by
    by_cases hj : j<0
    · exact Or.inl (active hj)
    · exact Or.inr (by omega)
  have extend : Q^(j+1)=Q^j*Q := by
    by_cases h : Q=0
    · have nj : 0≤j := by by_contra! hneg; exact active hneg h
      lift j to ℕ using nj
      rw [←Int.natCast_one,←Int.natCast_add,zpow_natCast,zpow_natCast,pow_succ]
    · exact zpow_add_one₀ h j
  have quad := (((hasDerivAt_id' t).pow 2).const_mul b).const_add a
  have step := (hasDerivAt_zpow (j+1) Q within).comp t quad
  have res := ((((hasDerivAt_id' t).const_mul c).mul step).mul_const a⁻¹)
  apply res.congr_deriv
  simp only [Int.add_sub_cancel,Int.cast_add,Int.cast_one,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  change ((c*Q^(j+1)+c*t*((↑j+1)*Q^j*(b*(2*t))))*a⁻¹)=Q^j*(c+d*t^2)
  rw [extend]
  field_simp [a0]
  dsimp [Q]
  linear_combination -(a+b*t^2)^j*t^2*(rel)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

def lp54QuadraticBounds_sample (a p : ℝ) (s : String) : ℝ :=
  if s="p" then p else if s="a" then a else if s="b" then 1 else 0

def lp54QuadraticBounds_Active (r : CRule) := ∃ env : String → ℝ, (∀ g∈r.conditions,g.Holds .real env) ∧
  (∀ᶠ v in 𝓝 (1:ℝ), Defined Interp.real (Function.update env "x" v) r.body) ∧
  eval Interp.real (Function.update env "x" 1) r.body ≠ 0

end

section
open OSR OSR.Calculus

def lower : CRule where
  id := "integration.release4173_1_1_2_1_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.gt (.var "p") (.int (0)), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (6)) (.var "p")))]
  independent := ["a", "b", "p"]
  priority := 211
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def raiseRule : CRule where
  id := "integration.release4173_1_1_2_1_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .or (.int (.app2 .mul (.int (4)) (.var "p"))) (.int (.app2 .mul (.int (6)) (.var "p")))]
  independent := ["a", "b", "p"]
  priority := 215
  description := "Shift the quadratic exponent by one in a single residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem lp55QuadraticKernels_quadratic {K : Type} [NontriviallyNormedField K] (a b t : K) :
    HasDerivAt (fun z : K => a+b*z^2) (b*(2*t)) t := by
  simpa using (((hasDerivAt_id' t).pow 2).const_mul b).const_add a

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem affineSlope {K : Type} [NontriviallyNormedField K] [CharZero K] (a b c d t : K) (j : ℤ) (hb : b≠0) (den : 2*(j:K)+3≠0)
    (ok : j<0 → a+b*t^2≠0) (F : K → K) (s : HasDerivAt F ((a+b*t^2)^j) t) :
    HasDerivAt (fun z => d*z*(a+b*z^2)^(j+1)*(b*(2*(j:K)+3))⁻¹ +
      (-1)*((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹*F z))
      ((a+b*t^2)^j*(c+d*t^2)) t := by
  have adm : a+b*t^2≠0 ∨ 0≤j+1 := by by_cases h : j<0; exact Or.inl (ok h); exact Or.inr (by omega)
  have Q := (hasDerivAt_zpow (j+1) _ adm).comp t (lp55QuadraticKernels_quadratic a b t)
  apply (((((hasDerivAt_id' t).const_mul d).mul Q).mul_const (b*(2*(j:K)+3))⁻¹).add
    ((s.const_mul ((a*d+(-1)*b*c*(2*(j:K)+3))*(b*(2*(j:K)+3))⁻¹)).const_mul (-1))).congr_deriv
  have next : (a+b*t^2)^(j+1)=(a+b*t^2)^j*(a+b*t^2) := by
    by_cases hz : a+b*t^2=0
    · have h : 0≤j := by by_contra! h; exact ok h hz
      simp [hz,zero_zpow (j+1) (by omega)]
    · exact zpow_add_one₀ hz _
  reduceSlope [mul_one,Int.add_sub_cancel,Int.cast_add,Int.cast_one,next]
  generalize hZ : 2*(j:K)+3=Z at den ⊢
  field_simp [hb,den]
  rw [← hZ]
  ring

end

section
open OSR OSR.Calculus

def pair : CRule where
  id := "integration.release4173_1_1_2_3_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.int (4)) (.var "p")) (.int (1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "p"]
  priority := 285
  description := "Quadratic-power reduction with one residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp55QuadraticRules_affine : CRule where
  id := "integration.release4173_1_1_2_3_r20"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:20"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p")))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .ne (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))) (.int (0))]
  independent := ["a", "b", "c", "d", "p"]
  priority := 299
  description := "Quadratic-power reduction with one residual integral."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m#20", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

end OSR.Toolkit

namespace OSR.Lp45RepeatedQuadraticKernel

section
open OSR.Lp41ShiftedPower

theorem nextDeriv {u : ℝ → ℝ} {D t : ℝ} (j : ℤ)
    (du : HasDerivAt u D t) (hd : j<0 → u t ≠ 0) :
    HasDerivAt (fun x => u x ^ (j+1)) (((j:ℝ)+1)*u t^j*D) t := by
  have good : u t ≠ 0 ∨ 0≤j+1 := by
    by_cases h : j<0
    · exact Or.inl (hd h)
    · exact Or.inr (by omega)
  simpa only [Function.comp_def,Int.cast_add,Int.cast_one,add_sub_cancel_right] using
    (hasDerivAt_zpow (j+1) (u t) good).comp t du

/-- Differentiate the explicit term plus any residual primitive. The input
power domains are retained, including zero bases with nonnegative exponents. -/
theorem recurrence (a b c d e f g t : ℝ) (m p q : ℤ) (H : ℝ → ℝ)
    (ha : a≠0) (hg : g≠0) (hdet : b*c-a*d≠0) (hp : (p:ℝ)+1≠0)
    (hm : m<0 → g*t≠0) (hA : p<0 → a+b*t^2≠0) (hC : q<0 → c+d*t^2≠0)
    (hr : HasDerivAt H ((g*t)^m*(a+b*t^2)^(p+1)*(c+d*t^2)^q*
        (c*(b*e-a*f)*((m:ℝ)+1) + e*2*(b*c-a*d)*((p:ℝ)+1) +
        d*(b*e-a*f)*((m:ℝ)+2*((p:ℝ)+(q:ℝ)+2)+1)*t^2)) t) :
    HasDerivAt (fun x => -(b*e-a*f)*(g*x)^(m+1)*(a+b*x^2)^(p+1)*(c+d*x^2)^(q+1)*
        (a*g*2*(b*c-a*d)*((p:ℝ)+1))⁻¹ + (a*2*(b*c-a*d)*((p:ℝ)+1))⁻¹*H x)
      ((g*t)^m*(a+b*t^2)^p*(c+d*t^2)^q*(e+f*t^2)) t := by
  have lin : HasDerivAt (fun x : ℝ => g*x) g t := by simpa using (hasDerivAt_id' t).const_mul g
  have dL := nextDeriv m lin hm
  have dA := nextDeriv p (Toolkit.hasDerivAt_real_even_quadratic a b t) hA
  have dC := nextDeriv q (Toolkit.hasDerivAt_real_even_quadratic c d t) hC
  apply (((((dL.const_mul (-(b*e-a*f))).mul dA).mul dC).mul_const _).add (hr.const_mul _)).congr_deriv
  simp only [Pi.mul_apply, next (g*t) m hm, next (a+b*t^2) p hA, next (c+d*t^2) q hC]
  field_simp
  ring

end

end OSR.Lp45RepeatedQuadraticKernel

namespace OSR.Lp46AlgebraKernels

section
open Filter Topology

/-- Transport a power when the two shifted powers are also defined at zero. -/
theorem split_power {K : Type*} [NontriviallyNormedField K] (x : K) (m n : ℤ)
    (source : m < 0 ∨ n < 0 → x ≠ 0) (cases : m = n ∨ m = 2*n-1) :
    (m-n < 0 → x ≠ 0) ∧ x^m = x^(m-n)*x^n := by
  by_cases hx : x=0
  · have hm : 0 ≤ m := by by_contra! h; exact source (Or.inl h) hx
    have hn : 0 ≤ n := by by_contra! h; exact source (Or.inr h) hx
    have hmn : 0 ≤ m-n := by rcases cases with h|h <;> omega
    refine ⟨fun h=>by omega,?_⟩
    lift m-n to ℕ using hmn with u hu
    lift n to ℕ using hn with v hv
    have h : m = ((u+v:ℕ):ℤ) := by omega
    rw [h,zpow_natCast,zpow_natCast,zpow_natCast,pow_add]
  · exact ⟨fun _=>hx, by rw [←zpow_add₀ hx,sub_add_cancel]⟩

theorem affine_factor {K : Type*} [Field K] {a b c d x : K}
    (relation:b*c^2+a*d^2=0) :
    a*((c+d*x)*(c-d*x))=c^2*(a+b*x^2) := by
  linear_combination -(x^2)*relation

end

end OSR.Lp46AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜}

theorem proportionalPower (a b c d y : 𝕜) (p q : ℤ) (hb : b ≠ 0) (h : b*c = a*d)
    (ha : a+b*y ≠ 0) : (a+b*y)^p * (c+d*y)^q = (d*b⁻¹)^q * (a+b*y)^(p+q) := by
  have eq : c + d*y = d*b⁻¹*(a+b*y) := by
    field_simp
    linear_combination h
  rw [eq, mul_zpow, zpow_add₀ ha]
  ring

end

section
open OSR OSR.Calculus Filter Topology

def lp39AlgebraFalse_env0 {K : Type} [Zero K] [One K] (s : String) : K := if s = "b" ∨ s = "m" ∨ s = "p" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem r1213c29_proof (I : Interp K) : AntiderivRecHolds I "x"
    r1213c29.conditions r1213c29.body r1213c29.result r1213c29.integrals := by
  apply holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "d")+(env "a"*env "e"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int (0))) (by simp [r1213c29])).2.2
    simpa [eval] using H
  have E1 : ((env "c"*env "d")+(env "b"*env "e"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int (0))) (by simp [r1213c29])).2.2
    simpa [eval] using H
  have E2 : env "m"=env "p" := by
    have H := (guards (.eq (.var "m") (.var "p")) (by simp [r1213c29])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [r1213c29,Defined,eval,E2,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [r1213c29,Defined,eval,E2,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "d")+(env "c"*env "e"*(z^3)))=(env "d"+(env "e"*z))*(env "a"+(env "b"*z)+(env "c"*(z^2))) := by
    linear_combination -z*E0-z^2*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4] at hz
    normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [r1213c29,Defined,eval,E2,hn,hp,i2,i3,i4,factor,mul_zpow]
    ring

end

section
open OSR OSR.Calculus Filter Topology

abbrev _root_.OSR.Handoff.Lp41AlgebraLinear.Helpers.denominator := Expr.app2 .mul (Expr.app2 .mul (.var "b") (.var "c")) (.var "n")

abbrev scaleGuard := Cond.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem lp42AlgebraScale_factor (b t w : K) (j p : ℤ) (good : b≠0 ∨ j=0) (avoid : 2*j+1<0 → t≠0) :
  (2*b^j)⁻¹ * (((b*t^2)^(p+j)*w)*(2*t)) = t^(2*j+1) * (b*t^2)^p * w := by
  rcases good with b0|rfl
  · by_cases nt : t=0
    · have h : 0<2*j+1 := by
        by_contra! h
        exact avoid (by omega) nt
      rw [nt,zero_zpow _ (by omega : 2*j+1≠0)];ring
    · have bt := mul_ne_zero b0 (pow_ne_zero 2 nt)
      rw [zpow_add₀ bt, mul_zpow b (t^2) j, ←Lp42SquareSubstitution.weight j t avoid]
      field_simp [zpow_ne_zero j b0]
  · simp
    ring

end

section
open OSR OSR.Calculus Filter Topology

theorem empty {K : Type} [NontriviallyNormedField K] [CharZero K] (I : Interp K)
    (env : String → K) (guards : ∀ c ∈ r1123c16.conditions, c.Holds I env) (z : K) :
    ¬ Defined I (Function.update env "x" z) r1123c16.body := by
  intro src
  have relation := guards r1123c16.conditions[1] (by exact List.getElem_mem ..)
  have two : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  simp [r1123c16,Cond.Holds,Defined,eval] at relation
  rcases hp : I.toInt? (env "p") with _|p
  · simp [r1123c16,Defined,eval,hp,two] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [r1123c16,Defined,eval,hp,hq,two] at src
  rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq] at relation
  have impossible : 2*(p+q+2)+1=0 := by
    apply (Int.cast_injective (α:=K))
    push_cast
    exact relation
  omega

def r19 : CRule where
  id := "integration.release4173_1_1_2_4_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (4)) (.var "p"))) (.int (5))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int (4)) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0)), .gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "m"))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  priority := 342
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RefS1_r20 : CRule where
  id := "integration.release4173_1_1_2_5_r25"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:25"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (2)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int (2)))) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (2)))) (.var "f"))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.gt (.int (-1)) (.var "q"), .gt (.var "r") (.int (1))]
  independent := ["a", "b", "c", "d", "e", "f", "q", "r"]
  priority := 425
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.5 (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m#25", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def r21 : CRule where
  id := "integration.release4173_1_1_2_6_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "g") (.int (2))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "q"))) (.int (1)))) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.var "p"))) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (2)) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int (1))))) (.int (1))))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.gt (.var "m") (.int (1))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p", "q"]
  priority := 450
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RefS1_r31 : CRule where
  id := "integration.release4173_1_1_2_9_r4"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:4"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))) (.var "p"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 652
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m#4", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RefS1_r41 : CRule where
  id := "integration.release4173_1_1_3_4_r24"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:24"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (2))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.app2 .add (.var "n") (.int (1))))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "b")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1)))))) (.pow (.var "x") (.var "n"))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (0)), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int (2))))) (.int (1))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  priority := 1000
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#24", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def lp53RefS1_r49 : CRule where
  id := "integration.release4173_1_1_1_7_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:10"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int (2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "C")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (2)))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (2)))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.var "m"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (3)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int (2)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int (2)) (.var "m")) (.int (1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int (1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.pow (.var "x") (.int (2)))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.var "m")), .gt (.var "m") (.int (0))]
  independent := ["A", "C", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  priority := 2145
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.SymDeriv Filter Topology

def weight : Expr := .pow (.app2 .add (.app2 .add (.var "m") (.int 1))
  (.app2 .mul (.var "n") (.var "p"))) (.int (-1))

def scaleReduction_product (k : Expr) : Expr := .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m"))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) k)

def leading : Expr := .app2 .mul (.app2 .mul (.var "x") (scaleReduction_product (.var "p"))) weight

def reduced : Expr := scaleReduction_product (.app2 .add (.var "p") (.int (-1)))

def scaleReduction_coeff : Expr := .app2 .mul (.app2 .mul (.var "a") (.app2 .mul (.var "n") (.var "p"))) weight

def rubi1132r83Lower : CRule where
  id := "integration.rubi_1_1_3_2_r83_lower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83"
  x := "x"
  shape := .antiderivRec
  body := scaleReduction_product (.var "p")
  result := .app2 .add leading (.app2 .mul scaleReduction_coeff (.var "I1"))
  integrals := [("I1", reduced)]
  independent := ["a", "b", "c", "d", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.int 1))
    (.app2 .mul (.var "n") (.var "p"))) (.int 0)]
  priority := 19331
  description := "RUBI 1.1.3.2 #83: reduce p without an inverse scale"
  provenance := {method := .derived, sources := [
    {name := "OpenSymbolicRules/Integration", revision := some "f84ed2a81702836c019e647e0a586b8d576ae7c6",
     locator := "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:83", license := some "MIT"},
    {name := "Rubi", revision := some "4.16.1", license := some "MIT",
     locator := "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m#83"}]}

def scaleSplit_shifted : Expr := .app2 .mul
  (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n")))
  (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.app2 .mul (.var "c") (.var "x")) (.var "n")))) (.app2 .add (.var "p") (.int (-1))))

end

section
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.4.1 #11 -/
def rubi1141r11 : CRule where
  id := "integration.rubi_1_1_4_1_r11"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "j"))) (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "j")))) (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "j"))) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "j", "n"]
  conditions := [.gt (.var "j") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))]
  priority := 9507
  description := "RUBI 1.1.4.1 #11"
  provenance := Statements.Helpers.integrationRec120_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:11" "1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p.m#11"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

/-- Polynomial identity used by the integration-by-parts rule. -/
theorem rubi1113r19_coefficient {K : Type} [CommRing K]
    (a b c d e f n p x : K) :
    b * (b * (c + d * x) * (e + f * x) +
      (a + b * x) * d * (n + 1) * (e + f * x) +
      (a + b * x) * f * (p + 1) * (c + d * x)) +
      (a ^ 2 * d * f * (n + p + 3) -
        b * (b * c * e + a * (d * e * (n + 1) + c * f * (p + 1))) +
        b * (a * d * f * (n + p + 4) -
          b * (d * e * (n + 2) + c * f * (p + 2))) * x) =
      d * f * (n + p + 3) * (a + b * x) ^ 2 := by
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_scaled {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    {a b c n p t : 𝕜} (hn : P.powDefined (c * t) n)
    (hp : P.powDefined (a + b * P.pow (c * t) n) p) :
    HasDerivAt (fun v => P.pow (a + b * P.pow (c * v) n) p) (p * P.pow (a + b * P.pow (c * t) n) p *
      (b * (n * c * P.pow (c * t) n / (c * t))) / (a + b * P.pow (c * t) n)) t :=
  K.hasDerivAt_comp' (f := fun v => a + b * P.pow (c * v) n) hp
    (((K.hasDerivAt_scale hn).const_mul b).const_add a)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem pow_scaled_monomial {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  subst hn
  rw [K.pow_add_int _ _ _ (mul_ne_zero he (K.ne_zero _ _ hx)), K.pow_int, K.pow_int, mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, K.shift_defined _ _ _ hm, rfl⟩

omit [CharZero 𝕜] in
theorem lower_int {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P) {e x m n : 𝕜} {k : ℤ}
    (he : e ≠ 0) (hn : n = k) (hx : P.powDefined x n) (hm : P.powDefined (e * x) m) :
    P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.pow x n ≠ 0 ∧ P.powDefined (e * x) (m + -n) ∧
      P.pow (e * x) (m + -n) = P.pow (e * x) m * (P.pow e n * P.pow x n)⁻¹ := by
  subst hn
  have hx0 := K.ne_zero _ _ hx
  rw [← Int.cast_neg, K.pow_add_int _ _ _ (mul_ne_zero he hx0), K.pow_int, K.pow_int, zpow_neg,
    mul_zpow]
  exact ⟨K.int_defined _ _ he, zpow_ne_zero _ he, zpow_ne_zero _ hx0, K.shift_defined _ _ _ hm, rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Where `x^n` is defined, `x^(-n) = (x^n)⁻¹` and `x^n ≠ 0`. -/
theorem npow_inv {x n : ℝ} (h : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k) :
    x ^ (-n) = (x ^ n)⁻¹ ∧ x ^ n ≠ 0 := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨Real.rpow_neg h.le _, (Real.rpow_pos_of_pos h _).ne'⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨rfl, zpow_ne_zero _ h⟩

/-- Where `x^n` is defined, `x^(n k) = (x^n)^k` for an integer `k`. -/
theorem section1StatedRewrites_pow_mul_int {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    x ^ (n * k) = (x ^ n) ^ k := by
  rcases h with h | ⟨h, j, rfl⟩
  · rw [Real.rpow_mul h.le, Real.rpow_intCast]
  · rw [← Int.cast_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_mul]

/-- `b + a x^(-n) = (x^n)⁻¹ (a + b x^n)` where `x^n` is defined. -/
theorem flip_eq {x n : ℝ} (a b : ℝ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    b + a * x ^ (-n) = (x ^ n)⁻¹ * (a + b * x ^ n) := by
  obtain ⟨e, hne⟩ := npow_inv h
  rw [e]
  field_simp
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.3 #13 -/
def r1113c13 : CRule where
  id := "integration.release4173_1_1_1_3_r13"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "p", "a", "b", "c", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 1) (.var "p")]
  priority := 200120
  description := "Rubi 4.17.3.0 1.1.1.3 #13"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#13"

/-- Rubi 4.17.3.0 1.1.1.3 #32 -/
def r1113c32 : CRule where
  id := "integration.release4173_1_1_1_3_r32"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.var "p"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "m") (.var "p"))))))) (.var "x")))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 200139
  description := "Rubi 4.17.3.0 1.1.1.3 #32"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#32"

/-- Rubi 4.17.3.0 1.1.1.3 #34 -/
def r1113c34 : CRule where
  id := "integration.release4173_1_1_1_3_r34"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))) (.var "x")))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 200141
  description := "Rubi 4.17.3.0 1.1.1.3 #34"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#34"

/-- RUBI 1.1.1.3 #12 -/
def rubi1113r12 : CRule where
  id := "integration.rubi_1_1_1_3_r12"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "p", "a", "b", "c", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 1) (.var "p")]
  priority := 200196
  description := "RUBI 1.1.1.3 #12"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#12"

/-- Rubi 4.17.3.0 1.1.1.7 #6 -/
def r1117c6 : CRule where
  id := "integration.release4173_1_1_1_7_r6"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "B")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 4) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "A", "B", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 1)]
  priority := 200370
  description := "Rubi 4.17.3.0 1.1.1.7 #6"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#6"

/-- RUBI 1.2.1.2 #40 -/
def rubi1212r40 : CRule where
  id := "integration.rubi_1_2_1_2_r40"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["d", "e", "m", "a", "c", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 200651
  description := "RUBI 1.2.1.2 #40"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:40" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#40"

/-- Rubi 4.17.3.0 1.1.3.3 #18 -/
def r1133c18 : CRule where
  id := "integration.release4173_1_1_3_3_r18"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")))]
  independent := ["a", "b", "n", "p", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)]
  priority := 201161
  description := "Rubi 4.17.3.0 1.1.3.3 #18"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#18"

end

end OSR.Toolkit

namespace OSR.Lp49AlgebraKernels

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
variable {K : Type*} [Field K]

theorem inner_factor (a b c d Y : K) (ha : a≠0) (rel : b^2*c+a^2*d=0) :
    c+d*Y^2=c*(a^2)⁻¹*((a+b*Y)*(a+ -(b*Y))) := by
  field_simp [ha]
  linear_combination Y^2*rel

theorem inner_power (a c A B Q : K) (m : ℤ) (guard : a≠0 ∨ m=0)
    (eqQ : a≠0 → Q=c*(a^2)⁻¹*(A*B)) (dA : -m<0 → A≠0) (dQ : m<0 → Q≠0) :
    (2*m<0 → a≠0) ∧ a^(2*m)≠0 ∧ (m<0 → c≠0 ∧ B≠0) ∧
      A^(-m)*Q^m=c^m*(a^(2*m))⁻¹*B^m := by
  by_cases hm : m=0
  · simp [hm]
  have ha := guard.resolve_right hm
  have eqn := eqQ ha
  have hn (neg : m<0) : c≠0 ∧ A≠0 ∧ B≠0 := by
    have h := dQ neg
    rw [eqn] at h
    simp only [ne_eq,mul_eq_zero,not_or] at h
    tauto
  have hA : A≠0 := by
    rcases lt_or_gt_of_ne hm with h|h
    · exact (hn h).2.1
    · exact dA (by omega)
  refine ⟨fun _=>ha,zpow_ne_zero _ ha,fun h => ⟨(hn h).1,(hn h).2.2⟩,?_⟩
  rw [eqn,mul_zpow,mul_zpow,mul_zpow,inv_zpow,zpow_neg]
  have ee : (a^2)^m=a^(2*m) := by rw [←zpow_natCast,←zpow_mul]; norm_num
  rw [ee]
  have cancel := inv_mul_cancel₀ (zpow_ne_zero m hA)
  linear_combination c^m*(a^(2*m))⁻¹*B^m*cancel

end

end OSR.Lp49AlgebraKernels

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem complex_sign_exclusions (p : ℂ) :
    (OSR.Interp.complex.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (OSR.Interp.complex.lt p (-1) → p + 1 ≠ 0) := by
  simp only [OSR.Interp.complex]
  refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fun h h0 => ?_⟩ <;>
    have h1 := congrArg Complex.re h0 <;> have h2 := h.2.2 <;> simp at h1 h2 <;> linarith

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem square_defined_or (x : 𝕜) (q : Prop) :
    (∃ n, OSR.intValue? (2 : 𝕜) = some n ∧ (n < 0 → ¬x = 0)) ∨ q :=
  Or.inl ⟨2, (OSR.intValue?_eq _ _).2 (by norm_num), fun h => absurd h (by norm_num)⟩

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- Every defined instance of the unmodified output must have a nonzero
determinant, including when a coefficient numerator also vanishes. -/
theorem lp43AlgebraCounterexample_necessary (I : Interp K) (env : String → K) (ok : Defined I env Rubi.S1_1_2_5.rule2.result) :
    env "b"*env "c" - env "a"*env "d"≠0 := by
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  simpa [Rubi.S1_1_2_5.rule2,Defined,eval,im,sub_eq_add_neg] using ok

def bad (s:String) : K := if s="b" ∨ s="d" ∨ s="f" then 0 else 1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem noInt_2_3 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (2 * 3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((2 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_3_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((3 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_3 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (3⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((3 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_5_4 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (5 * 4⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((5 : ℤ) : 𝕜) = ((4 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_6 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((1 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

theorem noInt_7_6 [CharZero 𝕜] (I : Interp 𝕜) (q : ℤ → Prop) :
    (∃ n, I.toInt? (7 * 6⁻¹ : 𝕜) = some n ∧ q n) ↔ False := by
  simp only [iff_false]
  rintro ⟨n, h, -⟩
  have h1 := (I.toInt?_eq _ _).1 h
  have h2 : ((7 : ℤ) : 𝕜) = ((6 * n : ℤ) : 𝕜) := by
    push_cast
    rw [← h1]
    field_simp
  have h3 := Int.cast_injective h2
  omega

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.4 #9 -/
def r1114c9 : CRule where
  id := "integration.release4173_1_1_1_4_r9"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1))))) (.var "x")))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p", "g", "h"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 200266
  description := "Rubi 4.17.3.0 1.1.1.4 #9"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#9"

/-- Rubi 4.17.3.0 1.1.1.4 #11 -/
def r1114c11 : CRule where
  id := "integration.release4173_1_1_1_4_r11"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f")))) (.var "g"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "h"))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))) (.var "x")))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p", "g", "h"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 200268
  description := "Rubi 4.17.3.0 1.1.1.4 #11"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#11"

/-- Rubi 4.17.3.0 1.1.1.4 #13 -/
def r1114c13 : CRule where
  id := "integration.release4173_1_1_1_4_r13"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "h")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.var "m")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.var "g")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.app2 .mul (.var "h") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)))))))) (.var "x")))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f", "p", "g", "h"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))]
  priority := 200270
  description := "Rubi 4.17.3.0 1.1.1.4 #13"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#13"

/-- Rubi 4.17.3.0 1.1.1.4 #20 -/
def r1114c20 : CRule where
  id := "integration.release4173_1_1_1_4_r20"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "d")) (.var "f")) (.var "h")) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m")]
  priority := 200277
  description := "Rubi 4.17.3.0 1.1.1.4 #20"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#20"

/-- Rubi 4.17.3.0 1.1.1.4 #22 -/
def r1114c22 : CRule where
  id := "integration.release4173_1_1_1_4_r22"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.var "m")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))))) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.var "m") (.int 1))))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "e", "f", "g", "h", "c", "d"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 0)]
  priority := 200279
  description := "Rubi 4.17.3.0 1.1.1.4 #22"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#22"

/-- Rubi 4.17.3.0 1.1.1.4 #24 -/
def r1114c24 : CRule where
  id := "integration.release4173_1_1_1_4_r24"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)))) (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "e", "f", "g", "h", "c", "d"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m")]
  priority := 200281
  description := "Rubi 4.17.3.0 1.1.1.4 #24"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#24"

/-- Rubi 4.17.3.0 1.1.1.4 #27 -/
def r1114c27 : CRule where
  id := "integration.release4173_1_1_1_4_r27"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 3)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int 3))) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 3))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 3)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "d")) (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.var "m") (.int 2)]
  priority := 200284
  description := "Rubi 4.17.3.0 1.1.1.4 #27"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#27"

/-- Rubi 4.17.3.0 1.1.1.4 #35 -/
def r1114c35 : CRule where
  id := "integration.release4173_1_1_1_4_r35"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int 2))) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "c")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "f")) (.var "h")) (.var "m"))))) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 4) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.var "e") (.var "h")))) (.var "m")))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "m", "c", "d", "e", "f", "g", "h"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 1)]
  priority := 200291
  description := "Rubi 4.17.3.0 1.1.1.4 #35"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#35"

/-- Rubi 4.17.3.0 1.1.1.4 #40 -/
def r1114c40 : CRule where
  id := "integration.release4173_1_1_1_4_r40"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "p", "g", "h", "q", "a", "b", "c", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 1) (.var "p")]
  priority := 200295
  description := "Rubi 4.17.3.0 1.1.1.4 #40"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#40"

/-- RUBI 1.1.1.4 #38 -/
def rubi1114r38 : CRule where
  id := "integration.rubi_1_1_1_4_r38"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["e", "f", "p", "g", "h", "q", "a", "b", "c", "d"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int 1) (.var "p")]
  priority := 200343
  description := "RUBI 1.1.1.4 #38"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:38" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#38"

/-- Rubi 4.17.3.0 1.1.3.1 #35 -/
def r1131c35 : CRule where
  id := "integration.release4173_1_1_3_1_r35"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:35"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "p")]
  priority := 200996
  description := "Rubi 4.17.3.0 1.1.3.1 #35"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#35"

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem r1122c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_2.rule3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_2.rule3.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_2.rule3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_2.rule3.result := by
  let env (s:String) : K := if s="p" then (-2:K) else if s="a" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_2.rule3,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_2.rule3,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_2.rule3,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_2.rule3,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1124c2_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule2.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule2.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule2.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule2.result := by
  let env (s:String) : K := if s="d" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule2,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.S1_1_2_4.rule2,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [Rubi.S1_1_2_4.rule2,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule2,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1124c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule3.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule3.result := by
  let env (s:String) : K := if s="d" ∨ s="m" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule3,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.S1_1_2_4.rule3,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [Rubi.S1_1_2_4.rule3,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule3,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1124c22_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_4.rule22.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_4.rule22.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_4.rule22.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_4.rule22.result := by
  let env (s:String) : K := if s="p" then (-2:K) else if s="a" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_4.rule22,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_4.rule22,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_4.rule22,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_4.rule22,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1127c10_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_7.rule10.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_7.rule10.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_7.rule10.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_7.rule10.result := by
  let env (s:String) : K := if s="a" ∨ s="p" then (-1:K) else if s="n" then (0:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_7.rule10,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    have H := (show ContinuousAt (fun w:K => -1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (-1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H] with z hz
    norm_num at hz
    norm_num [Rubi.S1_1_2_7.rule10,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,hz]
  · norm_num [Rubi.S1_1_2_7.rule10,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_7.rule10,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1129c6_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_9.rule6.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_9.rule6.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_9.rule6.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_9.rule6.result := by
  let env (s:String) : K := if s="b" then (-2:K) else if s="d" then (2:K) else if s="a" ∨ s="c" ∨ s="e" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_9.rule6,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_9.rule6,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_9.rule6,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_9.rule6,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

theorem r1129c26_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.S1_1_2_9.rule26.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.S1_1_2_9.rule26.body) ∧
    eval I (Function.update env "x" t) Rubi.S1_1_2_9.rule26.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.S1_1_2_9.rule26.result := by
  let env (s:String) : K := if s="e" ∨ s="g" ∨ s="p" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [Rubi.S1_1_2_9.rule26,env,Cond.Holds,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [Rubi.S1_1_2_9.rule26,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p,nz]
  · norm_num [Rubi.S1_1_2_9.rule26,env,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]
  · norm_num [Rubi.S1_1_2_9.rule26,env,Defined,eval,cast5n,toInt_neg_four,toInt_neg_three,toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one,toInt_two,toInt_three,toInt_four,cast5p,cast6p,cast7p]

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted OSR.Lp48AlgebraKernels OSR.Lp49AlgebraKernels
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff0 : Expr := .app2 .mul (.int (1)) (.pow (.pow (.var "a") (.var "m")) (.int (-1)))

def _root_.OSR.Handoff.Lp49AlgebraProofs.Helpers.coeff6 : Expr := .pow (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "m")

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Laws for products of exponents and of bases, where the powers involved are defined. -/
structure PowerLaws (I : Interp 𝕜) (P : PowerExt I) : Prop where
  pow_ne : ∀ u p, P.powDefined u p → P.pow u p ≠ 0
  defined_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.powDefined u (p * k)
  pow_mul_int : ∀ u p (k : ℤ), P.powDefined u p → P.pow u (p * k) = P.pow u p ^ k
  defined_add : ∀ u p q, P.powDefined u p → P.powDefined u q → P.powDefined u (p + q)
  pow_add : ∀ u p q, P.powDefined u p → P.powDefined u q →
    P.pow u (p + q) = P.pow u p * P.pow u q
  pos_defined : ∀ e q, I.lt 0 e → P.powDefined e q
  pos_mul_defined : ∀ e u q, I.lt 0 e → P.powDefined u q → P.powDefined (e * u) q
  pos_mul_pow : ∀ e u q, I.lt 0 e → P.powDefined u q →
    P.pow (e * u) q = P.pow e q * P.pow u q

theorem complex_pos {e : ℂ} (h : Interp.complex.lt 0 e) :
    ∃ r : ℝ, 0 < r ∧ e = r := by
  obtain ⟨-, h1, h2⟩ := h
  exact ⟨e.re, by simpa using h2, Complex.ext (by simp) (by simpa using h1)⟩

/-- Splitting `x ^ s` as `x ^ r * x ^ (s - r)`. -/
theorem _root_.OSR.FractionalPower.PowerCalc.lowered {I : Interp 𝕜} {P : PowerExt I}
    (_ : PowerCalc I P) (L : PowerLaws I P) {x r s : 𝕜} (hr : P.powDefined x r)
    (hs : P.powDefined x s) :
    P.powDefined x (s + -r) ∧ P.pow x s = P.pow x r * P.pow x (s + -r) := by
  have hn : P.powDefined x (-r) := by
    have := L.defined_mul_int x r (-1) hr
    rwa [show r * ((-1 : ℤ) : 𝕜) = -r by push_cast; ring] at this
  have hd := L.defined_add x s (-r) hs hn
  refine ⟨hd, ?_⟩
  rw [← L.pow_add x r _ hr hd]
  congr 1; ring

/-- Moving the power `(x ^ r) ^ k` into a power of `e x`, when `k r` is an integer or `e` is
positive. -/
theorem _root_.OSR.FractionalPower.PowerCalc.scaled {I : Interp 𝕜} {P : PowerExt I}
    (K : PowerCalc I P) (L : PowerLaws I P) {e x m r : 𝕜} {k : ℤ}
    (hX : P.powDefined (e * x) m) (hR : P.powDefined x r)
    (hc : (∃ j : ℤ, (k : 𝕜) * r = j) ∨ I.lt 0 e) :
    P.powDefined e (k * r) ∧ P.pow e (k * r) ≠ 0 ∧ P.powDefined (e * x) (m + k * r) ∧
      P.pow (e * x) (m + k * r) = P.pow (e * x) m * (P.pow e (k * r) * P.pow x r ^ k) := by
  have hex := K.ne_zero _ _ hX
  have he : e ≠ 0 := left_ne_zero_of_mul hex
  have hxk : P.pow x r ^ k = P.pow x (k * r) := by rw [← L.pow_mul_int x r k hR, mul_comm]
  have hxd : P.powDefined x (k * r) := by
    have := L.defined_mul_int x r k hR
    rwa [mul_comm] at this
  rw [hxk]
  rcases hc with ⟨j, hj⟩ | hpos
  · rw [hj]
    refine ⟨K.int_defined e j he, ?_, K.shift_defined _ _ j hX, ?_⟩
    · rw [K.pow_int]; exact zpow_ne_zero j he
    · rw [K.pow_add_int _ _ j hex, K.pow_int, K.pow_int, mul_zpow]
  · have hd := L.pos_mul_defined e x _ hpos hxd
    refine ⟨L.pos_defined e _ hpos, L.pow_ne _ _ (L.pos_defined e _ hpos),
      L.defined_add _ _ _ hX hd, ?_⟩
    rw [L.pow_add _ _ _ hX hd, L.pos_mul_pow e x _ hpos hxd]

/-- The value `1` at the listed metavariables and `0` at the others. -/
def ones (names : List String) : String → 𝕜 := fun s => if s ∈ names then 1 else 0

/-- Cancelling `a + b y` between opposite integer powers, where `c + d y²` is a multiple of
`a² - b² y²`. -/
theorem cancelConjugate {a b c d y : 𝕜} (k : ℤ) (ha : a ≠ 0)
    (h : b ^ 2 * c + a ^ 2 * d = 0) (hA : a + b * y ≠ 0) (hC : c + d * y ^ 2 ≠ 0) :
    c ≠ 0 ∧ a + -(b * y) ≠ 0 ∧
      (a + b * y) ^ (-k) * (c + d * y ^ 2) ^ k =
        c ^ k * ((a ^ (2 * k))⁻¹) * (a + -(b * y)) ^ k := by
  have e : c + d * y ^ 2 = c * (a ^ 2)⁻¹ * (a + -(b * y)) * (a + b * y) := by
    field_simp
    linear_combination y ^ 2 * h
  have hc : c ≠ 0 := by rintro rfl; exact hC (by rw [e]; simp)
  have hB : a + -(b * y) ≠ 0 := fun h0 => hC (by rw [e, h0]; simp)
  refine ⟨hc, hB, ?_⟩
  rw [e, mul_zpow, mul_zpow, mul_zpow, zpow_neg, inv_zpow, zpow_mul, zpow_ofNat]
  have := zpow_ne_zero k hA
  field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 1.1.1.1 #29 -/
def r1111c29 : CRule where
  id := "integration.release4173_1_1_1_1_r29"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.var "p")) (.pow (.pow (.var "x") (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["m", "a", "n", "p"]
  priority := 200022
  description := "Rubi 4.17.3.0 1.1.1.1 #29"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#29"

/-- Rubi 4.17.3.0 1.1.1.1 #35 -/
def r1111c35 : CRule where
  id := "integration.release4173_1_1_1_1_r35"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.var "m"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "i"))) (.var "p")) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "j"))) (.var "q"))) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .mul (.var "i") (.var "p")) (.app2 .mul (.var "j") (.var "q")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "i") (.var "p"))) (.app2 .mul (.var "j") (.var "q"))))))]
  independent := ["u", "a", "m", "b", "i", "p", "c", "j", "q"]
  priority := 200028
  description := "Rubi 4.17.3.0 1.1.1.1 #35"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#35"

/-- Rubi 4.17.3.0 1.1.1.1 #38 -/
def r1111c38 : CRule where
  id := "integration.release4173_1_1_1_1_r38"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:38"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p"))) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.var "p")) (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "q"))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "k"))) (.var "r"))) (.pow (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "k") (.var "r"))))))]
  independent := ["u", "a", "m", "p", "b", "n", "q", "c", "k", "r"]
  priority := 200031
  description := "Rubi 4.17.3.0 1.1.1.1 #38"
  provenance := release "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#38"

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem real_scale' (e x m n : ℝ) (he : PowerExt.real.powDefined e n)
    (hx : PowerExt.real.powDefined x n) (hm : PowerExt.real.powDefined (e * x) m) :
    PowerExt.real.powDefined e n ∧ PowerExt.real.pow e n ≠ 0 ∧
      PowerExt.real.powDefined (e * x) (m + n) ∧ PowerExt.real.pow (e * x) (m + n) =
        PowerExt.real.pow (e * x) m * (PowerExt.real.pow e n * PowerExt.real.pow x n) := by
  have he0 := PowerCalc.real.ne_zero _ _ he
  rcases he with he | ⟨-, k, hk⟩
  · rcases hx with hx | ⟨hx0, k, hk⟩
    · have h := mul_pos he hx
      exact ⟨Or.inl he, (Real.rpow_pos_of_pos he n).ne', Or.inl h,
        (Real.rpow_add h m n).trans (congrArg _ (Real.mul_rpow he.le hx.le))⟩
    · exact pow_scaled_monomial PowerCalc.real he0 hk (Or.inr ⟨hx0, k, hk⟩) hm
  · exact pow_scaled_monomial PowerCalc.real he0 hk hx hm

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationNum1 OSR.IntegrationRec172 OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem mx : ("m" : String) ≠ "x" := by decide

/-- `∫ x^m = x^(m+1)/(m+1)` for `m ≠ -1`, in any interpretation.  The
integrand is defined only where `m` takes an integer value. -/
theorem power_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" Rubi.S1_1_1_1.listRule2.conditions Rubi.S1_1_1_1.listRule2.body Rubi.S1_1_1_1.listRule2.result := by
  intro env hc t hF
  have hm : env "m" ≠ -1 := by
    have h := hc (Statements.Helpers.neMinusOne "m") (by simp [Rubi.S1_1_1_1.listRule2])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [Rubi.S1_1_1_1.listRule2, Defined, eval, mx, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hm1 : env "m" + 1 ≠ 0 := fun h => hm (by linear_combination h)
  have hD : ∀ w, Defined I (Function.update env "x" w) Rubi.S1_1_1_1.listRule2.body ↔ (k < 0 → w ≠ 0) := by
    intro w
    simp [Rubi.S1_1_1_1.listRule2, Defined, eval, mx, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) Rubi.S1_1_1_1.listRule2.result ↔
      (k + 1 < 0 → w ≠ 0) := by
    intro w
    simp [Rubi.S1_1_1_1.listRule2, Defined, eval, mx, hk1, toInt_neg_one, hm1]
  have hE : ∀ w, eval I (Function.update env "x" w) Rubi.S1_1_1_1.listRule2.result =
      w ^ (k + 1) * (env "m" + 1)⁻¹ := by
    intro w
    simp [Rubi.S1_1_1_1.listRule2, eval, mx, hk1, toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) Rubi.S1_1_1_1.listRule2.body = t ^ k := by
    simp [Rubi.S1_1_1_1.listRule2, eval, mx, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hfun : (fun w => eval I (Function.update env "x" w) Rubi.S1_1_1_1.listRule2.result) =
        fun w => w ^ (k + 1) * (env "m" + 1)⁻¹ := funext hE
    rw [hEF, hfun]
    refine ((hasDerivAt_zpow (k + 1) t hne).mul_const _).congr_deriv ?_
    have h0 : (k : 𝕜) + 1 ≠ 0 := by rw [← hmk]; exact hm1
    rw [add_sub_cancel_right, hmk]
    push_cast
    rw [mul_comm ((k : 𝕜) + 1) (t ^ k), mul_inv_cancel_right₀ h0]

end

end OSR.Toolkit
