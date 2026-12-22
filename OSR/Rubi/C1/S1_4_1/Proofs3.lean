module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.Interp
public import OSR.Registry
public import OSR.Rubi.C1.S1_4_1.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_4_1

section
attribute [local simp] _root_.OSR.Toolkit.sin3_2 _root_.OSR.Toolkit.sin3_1 _root_.OSR.Toolkit.sin2_1 _root_.OSR.Toolkit.sin1_2 _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.logThree _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.cos3_2 _root_.OSR.Toolkit.cos3_1 _root_.OSR.Toolkit.cos2_1 _root_.OSR.Toolkit.cos1_2 _root_.OSR.Toolkit.cos1_1 _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Cond.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.Interp.complex,
    substEnv, substAt, recEnv, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.S4_3_9.nearNonzero; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
open OSR OSR.Calculus OSR.Lp47AlgebraWeighted
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem r141c66_weighted (I : Interp K) :
    WeightedStep I rule66.conditions rule66.body rule66.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [weightedEnv,rule66,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [weightedEnv,rule66,Defined,eval,hp,hn,im] at source
  project [weightedEnv,rule66,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "a"+env "b"*(env "c"+env "d"*z^jn)⁻¹ =
      (env "b"+env "a"*env "c"+env "a"*env "d"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ := by
    field_simp [den]
    ring
  rw [←ratio]
  grind

theorem rule66_real : rule66.Holds .real := single (r141c66_weighted _)

theorem rule66_complex : rule66.Holds .complex := single (r141c66_weighted _)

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S1_4_1.rule56 _root_.OSR.Rubi.S1_4_1.rule52 _root_.OSR.Rubi.S1_4_1.rule53
  _root_.OSR.Rubi.S1_4_1.rule2 _root_.OSR.Rubi.S1_4_1.rule16 _root_.OSR.Rubi.S1_4_1.rule34
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #66: `a + b / (c + d x^n)` over a common denominator, inside a power. -/
theorem r141c66_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule66.conditions rule66.body
      rule66.result rule66.integrals := by
  intro env _ t hF
  simp [rule66, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : c + d * P.pow x n ≠ 0) :
      (b + a * c + a * d * P.pow x n) * (c + d * P.pow x n)⁻¹ =
        a + b * (c + d * P.pow x n)⁻¹ := by
    field_simp
    ring
  have hC1 := hC.mono fun x h => K.ne_of_closed_neg_one h
  refine ⟨⟨⟨hN, hC⟩, (hC1.and hE).mono fun x h => (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hC1.self_of_nhds] at h1

theorem rule66_fractional_real : rule66.HoldsF .real :=
  r141c66_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule66_fractional_complex : rule66.HoldsF .complex :=
  r141c66_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule62_normalized_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule62_normalized.x rule62_normalized.conditions rule62_normalized.body rule62_normalized.result
      rule62_normalized.integrals rule62_normalized.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.int _) (by decide))) (.var rfl) (by
    decide))

theorem rule62_normalized_fractional_real : CRule.HoldsF rule62_normalized .real :=
  rule62_normalized_substF PowerCalc.real PowerAlg.real

theorem rule62_normalized_fractional_complex : CRule.HoldsF rule62_normalized .complex :=
  rule62_normalized_substF PowerCalc.complex PowerAlg.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rule63_normalized` with `(f x) ^ m` for the list's `(c x) ^ m` in the result, for an integer
`m` or `f > 0`. -/
def rule63_normalized_corrected : CRule := { rule63_normalized with
  id := rule63_normalized.id ++ "_corrected"
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")
  conditions := .or (.int (.var "m")) (.gt (.var "f") (.int 0)) :: rule63_normalized.conditions }

/-- RUBI 1.3.4 #11 of the normalizing rules: `(f x) ^ m/x ^ m` is constant. -/
theorem scaledMonomial_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (A : PowerAlg I P)
    (hs : ∀ e u p, I.lt 0 e → P.powDefined (e * u) p → P.powDefined u p) :
    AntiderivRecHoldsF I P "x" rule63_normalized_corrected.conditions
      rule63_normalized_corrected.body rule63_normalized_corrected.result
      rule63_normalized_corrected.integrals := by
  intro env hcs t hF
  simp [rule63_normalized_corrected, rule63_normalized, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hm, -⟩ := hcs
  have hx : ∀ v, P.powDefined (f * v) m → P.powDefined v m := fun v h => by
    rcases hm with hm | hm
    · exact K.defined_toInt (right_ne_zero_of_mul (K.ne_zero _ _ h)) hm
    · exact hs _ _ _ hm h
  have hm' : (∃ k : ℤ, m = k) ∨ I.lt 0 f :=
    hm.imp_left (Exists.imp fun k hk => (I.toInt?_eq _ _).1 hk)
  have hr : ∀ v, P.powDefined (f * v) m → P.pow (f * v) m * (P.pow v m)⁻¹ = P.pow f m :=
    fun v h => by
      rw [(A.mul_base f v m hm' h (hx v h)).2, mul_assoc,
        mul_inv_cancel₀ (A.ne_zero _ _ (hx v h)), mul_one]
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨⟨h1.mono hx, h2, h3⟩, fun Φ hΦ => ⟨⟨h1, h1.mono hx, h1.mono fun v h =>
    Or.inl (A.ne_zero _ _ (hx v h))⟩, ?_⟩⟩
  refine ((hΦ.const_mul (P.pow f m)).congr_of_eventuallyEq
    (h1.mono fun v h => congrArg (· * Φ "I1" v) (hr v h))).congr_deriv ?_
  rw [← hr t h1.self_of_nhds, mul_assoc, ← mul_assoc _ (P.pow t m),
    inv_mul_cancel₀ (A.ne_zero _ _ (hx t h1.self_of_nhds)), one_mul]

theorem rule63_normalized_corrected_fractional_real : rule63_normalized_corrected.HoldsF .real :=
  scaledMonomial_holdsF Interp.real PowerExt.real PowerCalc.real PowerAlg.real
    fun e u p he h => by
      change (0 : ℝ) < e at he
      rcases h with h | ⟨h, k, hk⟩
      · exact Or.inl (pos_of_mul_pos_right h he.le)
      · exact Or.inr ⟨right_ne_zero_of_mul h, k, hk⟩

theorem rule63_normalized_corrected_fractional_complex :
    rule63_normalized_corrected.HoldsF .complex :=
  scaledMonomial_holdsF Interp.complex PowerExt.complex PowerCalc.complex PowerAlg.complex
    fun e u p he h => by
      obtain ⟨-, hi, he⟩ : (0 : ℂ).im = 0 ∧ e.im = 0 ∧ (0 : ℂ).re < e.re := he
      rcases h with h | ⟨h, k, hk⟩
      · refine Or.inl ?_
        rw [Complex.mem_slitPlane_iff] at h ⊢
        simp only [Complex.mul_re, Complex.mul_im, hi, zero_mul, sub_zero, add_zero] at h
        exact h.imp (fun h => pos_of_mul_pos_right h (le_of_lt he)) right_ne_zero_of_mul
      · exact Or.inr ⟨right_ne_zero_of_mul h, k, hk⟩

end

end OSR.Rubi.S1_4_1
