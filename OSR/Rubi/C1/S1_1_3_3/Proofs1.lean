module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombination
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_1.Lemmas
public import OSR.Rubi.C1.S1_1_3.Lemmas
public import OSR.Rubi.C1.S1_1_3_3.Lemmas
public import OSR.Rubi.C1.S1_1_3_3.Stated
public import OSR.Rubi.C4.S4_3_9.Proofs1
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Tangent
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_1_3_3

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
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule3_real : rule3.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule3,Defined,eval,Interp.real,hn] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule3,Defined,eval,Interp.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rule3,Defined,eval,Interp.real,hq] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule3])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  constructor
  · intro z hz
    normalise [rule3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq] at hz
    tauto
  · intro w w0 sourceW
    normalise [rule3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0] at sourceW
    normalise [rule3,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hp,hq,w0]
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_3_r9 with non-degeneracy conditions (numerically checked) -/
def rule12_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r9_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["a", "b", "c", "d", "n", "q", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0),
    .or (.gt (.int (-1)) (.var "p")) (.ge (.var "q") (.int (-1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0)]
  priority := 18312
  description := "RUBI 1.1.3.3 #9"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.TrinomialProofs Filter Topology

set_option maxHeartbeats 1500000 in
theorem rule12_nondegenerate_real : rule12_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule12_nondegenerate.conditions rule12_nondegenerate.body rule12_nondegenerate.result rule12_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (explicitPart rule12_nondegenerate.result) (rule12_nondegenerate.integrals.head!.2)
    (coefficient rule12_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have hh := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, hn] at hh
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have hh := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, hp] at hh
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  rcases hq : Interp.real.toInt? (env "q") with _ | q
  · have hh := hF.self_of_nhds
    simp [rule12_nondegenerate, Defined, eval, hq] at hh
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
  have cond1 := hcs (rule12_nondegenerate.conditions[1]!) (by simp [rule12_nondegenerate])
  norm_num [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at cond1
  have cond4 := hcs (rule12_nondegenerate.conditions[4]!) (by simp [rule12_nondegenerate])
  norm_num [rule12_nondegenerate, Cond.Holds, Defined, eval, Interp.real, en, ep, eq] at cond4
  have h0 := hF.self_of_nhds
  norm_num [rule12_nondegenerate, Defined, eval, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rule12_nondegenerate, explicitPart, coefficient, Defined, Ok, Calc.real, d, eval, Expr.varList, hn, hp, hq, hnPred, hnSucc, hpPred, hpSucc, hpBack, hqPred, hqSucc, hqBack]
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
  linear_combination (norm := ring1) P*Q*(env "b")*(env "d")*(t^(n + -1)*t)*
    (env "a"+env "b"*(t^(n + -1)*t)) * cond1

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_1_3_3_r11 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r11_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:11"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "a1") (.var "a2")) (.int (-1))))
  independent := ["a1", "b1", "a2", "b2", "c", "d", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0)]
  priority := 5010
  description := "RUBI 1.1.3.3 #11"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#11"

def rule10_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r8_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "a") (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "a") (.var "c")) (.int 0)]
  priority := 3130
  description := "RUBI 1.1.3.3 #8"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:8" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#8"

/-- rubi_1_1_3_3_r16 with NeQ[Multiply[b1, b2, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r16_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "non2")))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "non2")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p")) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.var "p"))))]
  independent := ["a1", "b1", "a2", "b2", "c", "d", "n", "p", "non2"]
  conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)]
  priority := 9108
  description := "rubi_1_1_3_3_r16 with NeQ[Multiply[b1, b2, Add[Multiply[n, Add[p, 1]], 1]], 0] (numerically checked)"
  provenance := migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#16"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Partial fractions of `1/((a + b x^n) (c + d x^n))`, in any interpretation. -/
theorem pfPower_holds (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule22.conditions rule22.body rule22.result
      rule22.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.Statements.Helpers.detBC (.int 0)) (by simp [rule22])
  simp [Cond.Holds, Defined, eval] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule22, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rule22, Defined, eval, Toolkit.toInt_neg_one] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rule22, Defined, eval, recEnv, Toolkit.toInt_neg_one, hK]
  · simp only [rule22, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rule22, Defined, eval, Toolkit.toInt_neg_one] at ht
    obtain ⟨-, hA, hB⟩ := ht
    have hfun : (fun w => eval I (recEnv env (rule22.integrals.map (·.1)) Φ "x" w)
        rule22.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rule22, eval, recEnv, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rule22, eval, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rule22_real : rule22.Holds .real := pfPower_holds Interp.real

theorem rule22_complex : rule22.Holds .complex := pfPower_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec109_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec109_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec109_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_1_3_3_r5 with NeQ[Multiply[a, n, Add[p, 1]], 0]; NeQ[Multiply[a, Add[p, 1]], 0] -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r5_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "q")) (.pow (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0), .gt (.var "q") (.int 0), .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9271
  description := "rubi_1_1_3_3_r5 with NeQ[Multiply[a, n, Add[p, 1]], 0]; NeQ[Multiply[a, Add[p, 1]], 0]"
  provenance := Helpers.integrationRec109_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1133r5Nondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule7_nondegenerate.conditions rule7_nondegenerate.body rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [rule7_nondegenerate])
  simp [Cond.Holds, Defined, eval] at heq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule7_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have gq := hc (.gt (.var "q") (.int 0)) (by simp [rule7_nondegenerate])
  rcases hk_p : I.toInt? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule7_nondegenerate, Defined, eval, hk_p] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule7_nondegenerate, Defined, eval, hk_p, hk_n] at h
  rcases hk_q : I.toInt? (env "q") with _ | kq
  · exfalso; have h := hF.self_of_nhds; simp [rule7_nondegenerate, Defined, eval, hk_p, hk_n, hk_q] at h
  have h_p : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_q : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  have hkq : 0 < kq := by
    simp only [Cond.Holds, Defined, eval, true_and] at gq
    rw [h_q] at gq
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((kq : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using gq
    exact_mod_cast (hlt _ _).1 h'
  have ep1 : I.toInt? (env "p" + 1) = some (kp + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "q" + -1 * 1) = some (kq - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have eq1' : I.toInt? (env "q" + -1) = some (kq - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hq0 : ¬ kq < 0 := by omega
  have hq1 : ¬ kq - 1 < 0 := by omega
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule7_nondegenerate.body → (j < 0 → w ≠ 0) ∧ (kp < 0 → (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq0] at h
    first | exact ⟨h.1.1, h.1.2⟩ | exact ⟨h.1, h.2.1⟩ | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq1]
    first | exact ⟨⟨h1, fun h => h2 (by omega)⟩, h1⟩ | exact ⟨h1, fun h => h2 (by omega), h1⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rule7_nondegenerate, Defined, eval, recEnv, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hq0, hA0]
    first | exact ⟨⟨h1, fun h => h2 (by omega)⟩, h1⟩ | exact ⟨h1, fun h => h2 (by omega), h1⟩ | (trace_state; sorry)
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hA0'⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht0 h)
      · exact Or.inr (by omega)
    have hAk : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ kp := by
      by_cases h : kp < 0
      · exact Or.inl (hA0' h)
      · exact Or.inr (by omega)
    have hAk1 : (env "a" + env "b" * t ^ j) ≠ 0 ∨ 0 ≤ kp + 1 := by
      rcases hAk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ (kp + 1) * (env "c" + env "d" * t ^ j) ^ (kq - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule7_nondegenerate.body = (env "a" + env "b" * t ^ j) ^ kp * (env "c" + env "d" * t ^ j) ^ kq := by
      simp [rule7_nondegenerate, eval, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one]
    set W1 := (env "a" * env "n" * (env "p" + 1))⁻¹ with hW1_def
    have hW2e : (env "a" * (env "p" + 1))⁻¹ = env "n" * W1 := by
      rw [hW1_def]; casesm* _ ∧ _; field_simp
    have hU : env "a" * env "n" * (env "p" + 1) * W1 = 1 := by
      rw [hW1_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval I (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ "x" w) rule7_nondegenerate.result) =
        fun w => -1 * w * (env "a" + env "b" * w ^ j) ^ (kp + 1) * (env "c" + env "d" * w ^ j) ^ kq * W1 + -1 * env "c" * env "q" * (env "n" * W1) * Φ "I1" w := by
      funext w
      rw [← hW2e]
      simp [rule7_nondegenerate, eval, recEnv, hk_p, hk_q, hk_n, ep1, eq1, eq1', Toolkit.toInt_neg_one, hW1_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t hx
    have hAd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hCd : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ hAk1) hAd
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow kq _ (Or.inr (by omega))) hCd
    have hX : HasDerivAt (fun w : 𝕜 => -1 * w) (-1 * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hAp).mul hCp).mul_const W1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht0 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hAk, show (env "c" + env "d" * t ^ j) ^ kq = (env "c" + env "d" * t ^ j) ^ (kq - 1) * (env "c" + env "d" * t ^ j) by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "a" + env "b" * t ^ j) ^ kp = Ap
    generalize (env "c" + env "d" * t ^ j) ^ (kq - 1) = Cq1
    generalize t ^ (j - 1) = T1 at k1 ⊢
    generalize t ^ j = Y at k1 ⊢
    clear_value W1
    simp only [h_p, h_n, h_q] at hU heq ⊢
    push_cast
    linear_combination (Ap*Cq1*(Y*env "d" + env "c")) * hU + (-Ap*Cq1*W1*Y*env "b"*env "d"*(kp : 𝕜) - Ap*Cq1*W1*Y*env "b"*env "d"*(kq : 𝕜) - Ap*Cq1*W1*Y*env "b"*env "d" - Ap*Cq1*W1*env "a"*env "d"*(kq : 𝕜) - Ap*Cq1*W1*env "b"*env "c"*(kp : 𝕜) - Ap*Cq1*W1*env "b"*env "c") * k1 + (-Ap*Cq1*W1*Y^2*env "b"*env "d" - Ap*Cq1*W1*Y*env "b"*env "c" - Ap*Cq1*W1*env "a"*(Y*env "d" + env "c")) * heq

theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := rubi1133r5Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := rubi1133r5Nondeg_holds Interp.complex Interp.complex_lt_rat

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
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **1.1.3.3 #11** with `a1 * a2 ≠ 0`. -/
theorem rubi1133r11Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule14_nondegenerate.conditions rule14_nondegenerate.body
      rule14_nondegenerate.result := by
  intro env hc t hF
  have hA : env "a1" * env "a2" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0)) (by simp [rule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcross : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
      (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcoef : env "a1" * env "a2" * env "d" +
      -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d"))
      (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2"))
        (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))
          (.int 1)))) (.int 0)) (by simp [rule14_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hhalf : env "non2" = env "n" * (2 : 𝕜)⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))
      (by simp [rule14_nondegenerate])
    have h' : (2 : 𝕜) ≠ 0 ∧ env "non2" = env "n" * (2 : 𝕜)⁻¹ := by
      simpa [Cond.Holds, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] using h
    exact h'.2
  rcases hkr : I.toInt? (env "non2") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, hkr] at h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule14_nondegenerate, Defined, eval, hkp] at h
  have hr : env "non2" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkr
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hj : j = 2 * k := by
    have hcast : (j : 𝕜) = 2 * (k : 𝕜) := by
      rw [hr, hn] at hhalf
      calc
        (j : 𝕜) = 2 * ((j : 𝕜) * 2⁻¹) := by field_simp
        _ = 2 * (k : 𝕜) := by rw [← hhalf]
    exact_mod_cast hcast
  have hExp : I.toInt? (env "n" * (2 : 𝕜)⁻¹) = some k :=
    (I.toInt?_eq _ _).2 (by rw [hn, hj]; push_cast; field_simp)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule14_nondegenerate.body →
      (k < 0 → w ≠ 0) ∧
      (q < 0 → env "a1" + env "b1" * w ^ k ≠ 0) ∧
      (q < 0 → env "a2" + env "b2" * w ^ k ≠ 0) := by
    intro w h
    simp [rule14_nondegenerate, Defined, eval, hkr, hkn, hkp] at h
    exact ⟨fun hk => h.1.1.1 hk, h.1.1.2, h.1.2.2⟩
  have hDG : ∀ w, (k < 0 → w ≠ 0) →
      (q < 0 → env "a1" + env "b1" * w ^ k ≠ 0) →
      (q < 0 → env "a2" + env "b2" * w ^ k ≠ 0) →
      Defined I (Function.update env "x" w) rule14_nondegenerate.result := by
    intro w hx hu hv
    have htwo : (2 : 𝕜) ≠ 0 := by norm_num
    simp [rule14_nondegenerate, Defined, eval, hExp, hkp1, Toolkit.toInt_neg_one, hA, htwo]
    constructor
    · constructor
      · exact fun hk => hx hk
      · exact fun hq => hu (by omega)
    · constructor
      · exact fun hk => hx hk
      · exact fun hq => hv (by omega)
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule14_nondegenerate.result =
        env "c" * w * (env "a1" + env "b1" * w ^ k) ^ (q + 1) *
          (env "a2" + env "b2" * w ^ k) ^ (q + 1) * (env "a1" * env "a2")⁻¹ := by
      intro w
      simp [rule14_nondegenerate, eval, hExp, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule14_nondegenerate.body =
        (env "a1" + env "b1" * t ^ k) ^ q * (env "a2" + env "b2" * t ^ k) ^ q *
          (env "c" + env "d" * t ^ (2 * k)) := by
      simp [rule14_nondegenerate, eval, hkr, hkn, hkp, hj]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule14_nondegenerate.result) =
        fun w => env "c" * w * (env "a1" + env "b1" * w ^ k) ^ (q + 1) *
          (env "a2" + env "b2" * w ^ k) ^ (q + 1) * (env "a1" * env "a2")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k := by
      by_cases hk : k < 0
      · exact Or.inl (ht.1 hk)
      · exact Or.inr (by omega)
    have hu : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases hq : q + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hv : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases hq : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a1" + env "b1" * t ^ k ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl (ht.2.1 hq)
      · exact Or.inr (by omega)
    have hv0 : env "a2" + env "b2" * t ^ k ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl (ht.2.2 hq)
      · exact Or.inr (by omega)
    have hkey : (k : 𝕜) * t ^ (k - 1) * t = (k : 𝕜) * t ^ k := by
      rcases em (k = 0) with hk | hk
      · subst hk; simp
      · have h' : t ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hk' : k < 0
          · exact Or.inl (ht.1 hk')
          · exact Or.inr (by omega)
        rw [show t ^ k = t ^ (k - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU : HasDerivAt (fun w => env "a1" + env "b1" * w ^ k)
        (env "b1" * ((k : 𝕜) * t ^ (k - 1))) t :=
      ((hasDerivAt_zpow k t hx).const_mul (env "b1")).const_add (env "a1")
    have hV : HasDerivAt (fun w => env "a2" + env "b2" * w ^ k)
        (env "b2" * ((k : 𝕜) * t ^ (k - 1))) t :=
      ((hasDerivAt_zpow k t hx).const_mul (env "b2")).const_add (env "a2")
    refine (((((hasDerivAt_id' t).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hU)).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv) hV)).mul_const _).congr_deriv ?_
    simp [Function.comp_def]
    rw [Toolkit.zpow_add_one_of _ _ hu0, Toolkit.zpow_add_one_of _ _ hv0, Toolkit.zpow_two_mul_eq_mul_self _ _ hx]
    generalize t ^ (k - 1) = R at hkey ⊢
    generalize t ^ k = T at hkey ⊢
    generalize (env "a1" + env "b1" * T) ^ q = P
    generalize (env "a2" + env "b2" * T) ^ q = Q
    rw [hn, hp, hj] at hcoef
    push_cast at hcoef ⊢
    have hAi : (env "a2")⁻¹ * (env "a1")⁻¹ = (env "a1" * env "a2")⁻¹ := by
      rw [mul_inv]
      ring
    rw [hAi]
    rw [mul_inv_eq_iff_eq_mul₀ hA]
    linear_combination
      (env "c" * (q + 1) * P * Q * env "b1" * (env "a2" + env "b2" * T)) * hkey +
      (env "c" * (q + 1) * P * Q * (env "a1" + env "b1" * T) * env "b2") * hkey +
      (env "c" * P * Q * T * (1 + (q + 1) * k)) * hcross -
      (P * Q * T * T) * hcoef

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real :=
  rubi1133r11Nondeg_holds Interp.real

theorem rule14_nondegenerate_complex : rule14_nondegenerate.Holds .complex :=
  rubi1133r11Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR.IntegrationNum1
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **1.1.3.3 #8** with `a * c ≠ 0`. -/
theorem rubi1133r8Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule10_nondegenerate.conditions rule10_nondegenerate.body
      rule10_nondegenerate.result := by
  intro env hc t hF
  have hA : env "a" * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))
      (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hsum : env "n" * (env "p" + env "q" + 2) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "n")
      (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0))
      (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hcoef : env "a" * env "d" * (env "p" + 1) +
      env "b" * env "c" * (env "q" + 1) = 0 := by
    have h := hc (.eq (.app2 .add
      (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1)))
      (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1))))
      (.int 0)) (by simp [rule10_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule10_nondegenerate, Defined, eval, hkq] at h
  have hn : env "n" = (n : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq : env "q" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hkq1 : I.toInt? (env "q" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rule10_nondegenerate.body →
      (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) ∧
      (q < 0 → env "c" + env "d" * w ^ n ≠ 0) := by
    intro w h
    simp [rule10_nondegenerate, Defined, eval, hkn, hkp, hkq] at h
    exact ⟨h.1.1, h.1.2, h.2.2⟩
  have hDG : ∀ w, (n < 0 → w ≠ 0) →
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) →
      (q < 0 → env "c" + env "d" * w ^ n ≠ 0) →
      Defined I (Function.update env "x" w) rule10_nondegenerate.result := by
    intro w hx hu hv
    simp [rule10_nondegenerate, Defined, eval, hkn, hkp, hkq, hkp1, hkq1, Toolkit.toInt_neg_one, hA]
    exact ⟨⟨fun hn => hx hn, fun hp => hu (by omega)⟩,
      ⟨fun hn => hx hn, fun hq => hv (by omega)⟩⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2.1 (hD w hw).2.2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule10_nondegenerate.result =
        w * (env "a" + env "b" * w ^ n) ^ (p + 1) *
          (env "c" + env "d" * w ^ n) ^ (q + 1) * (env "a" * env "c")⁻¹ := by
      intro w
      simp [rule10_nondegenerate, eval, hkn, hkp, hkq, hkp1, hkq1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule10_nondegenerate.body =
        (env "a" + env "b" * t ^ n) ^ p * (env "c" + env "d" * t ^ n) ^ q := by
      simp [rule10_nondegenerate, eval, hkn, hkp, hkq]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule10_nondegenerate.result) =
        fun w => w * (env "a" + env "b" * w ^ n) ^ (p + 1) *
          (env "c" + env "d" * w ^ n) ^ (q + 1) * (env "a" * env "c")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := by
      by_cases h : p + 1 < 0
      · exact Or.inl (ht.2.1 (by omega))
      · exact Or.inr (by omega)
    have hv : env "c" + env "d" * t ^ n ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hv0 : env "c" + env "d" * t ^ n ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have hkey : (n : 𝕜) * t ^ (n - 1) * t = (n : 𝕜) * t ^ n := by
      rcases em (n = 0) with h | h
      · subst h; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases h' : n < 0
          · exact Or.inl (ht.1 h')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hU : HasDerivAt (fun w => env "a" + env "b" * w ^ n)
        (env "b" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    have hV : HasDerivAt (fun w => env "c" + env "d" * w ^ n)
        (env "d" * ((n : 𝕜) * t ^ (n - 1))) t :=
      ((hasDerivAt_zpow n t hx).const_mul (env "d")).const_add (env "c")
    refine (((((hasDerivAt_id' t).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu) hU)).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hv) hV)).mul_const _).congr_deriv ?_)
    simp [Function.comp_def]
    rw [Toolkit.zpow_add_one_of _ _ hu0, Toolkit.zpow_add_one_of _ _ hv0]
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    generalize (env "a" + env "b" * T) ^ p = P
    generalize (env "c" + env "d" * T) ^ q = Q
    rw [hn] at hsum
    rw [hp, hq] at hsum hcoef
    push_cast at hsum hcoef ⊢
    have hAi : (env "c")⁻¹ * (env "a")⁻¹ = (env "a" * env "c")⁻¹ := by
      rw [mul_inv]
      ring
    rw [hAi]
    rw [mul_inv_eq_iff_eq_mul₀ hA]
    linear_combination
      (P * Q * ((↑p + 1) * env "b" * (env "c" + env "d" * T) +
        (↑q + 1) * env "d" * (env "a" + env "b" * T))) * hkey +
      (P * Q * T * (env "a" * env "d" + env "b" * env "c" + env "b" * env "d" * T)) * hsum -
      (P * Q * (↑n) * T) * hcoef

theorem rule10_nondegenerate_real : rule10_nondegenerate.Holds .real :=
  rubi1133r8Nondeg_holds Interp.real

theorem rule10_nondegenerate_complex : rule10_nondegenerate.Holds .complex :=
  rubi1133r8Nondeg_holds Interp.complex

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

/-- RUBI 1.1.3.3 #10 when a ≠ 0 -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r10_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:10"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "c", "d", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7080
  description := "RUBI 1.1.3.3 #10 when a ≠ 0"
  provenance := S1_1_3.Helpers.migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#10"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #10** with `a ≠ 0`. -/
theorem rubi1133r10Nondeg_holds (I : Interp 𝕜) :
    AntiderivHoldsUnder I "x" rule13_nondegenerate.conditions rule13_nondegenerate.body
      rule13_nondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hbc : env "b" * env "c" + -1 * env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have heq : env "a" * env "d" + -1 * env "b" * env "c" * (env "n" * (env "p" + 1) + 1) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [rule13_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_nondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule13_nondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  rw [hn, hp] at heq
  have hj : j ≠ 0 := by
    intro h
    apply hbc
    rw [h] at heq
    push_cast at heq
    linear_combination (-1 : 𝕜) * heq
  have hD : ∀ w, Defined I (Function.update env "x" w) rule13_nondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rule13_nondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rule13_nondegenerate.result := by
    intro w h1 h2
    simp [rule13_nondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, ha]
    exact ⟨fun h => h1 h, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rule13_nondegenerate.result =
        env "c" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ := by
      intro w
      simp [rule13_nondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule13_nondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q * (env "c" + env "d" * t ^ j) := by
      simp [rule13_nondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rule13_nondegenerate.result) =
        fun w => env "c" * w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine ((((hasDerivAt_id' t).const_mul (env "c")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (q + 1) _ hu) hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (-(V * T * t)) * heq

theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real :=
  rubi1133r10Nondeg_holds Interp.real

theorem rule13_nondegenerate_complex : rule13_nondegenerate.Holds .complex :=
  rubi1133r10Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.3 #16** with `a2 b1 + a1 b2 = 0` and `b1 b2 (n (p + 1) + 1) ≠ 0`:
`(a1 + b1 x^(n/2))(a2 + b2 x^(n/2)) = a1 a2 + b1 b2 xⁿ`. -/
theorem rubi1133r16Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) :
    AntiderivRecHolds I "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "non2" = env "n" * 2⁻¹ := by
    have h := hc (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Toolkit.toInt_neg_one] using h
  have hab : env "a2" * env "b1" + env "a1" * env "b2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  have hW : (env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0)) (by simp [rule19_nondegenerate])
    simpa [Cond.Holds, Defined, eval] using h
  rcases hkh : I.toInt? (env "non2") with _ | h
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hkh] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hkh, hkp] at h
  rcases hkn : I.toInt? (env "n") with _ | nn
  · exfalso
    have h := hF.self_of_nhds
    simp [rule19_nondegenerate, Defined, eval, hkh, hkp, hkn] at h
  have h_h : env "non2" = (h : 𝕜) := (I.toInt?_eq _ _).1 hkh
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have h_n : env "n" = 2 * (h : 𝕜) := by
    rw [← h_h, hn2]; field_simp
  have hnn : nn = 2 * h := by
    have h1 : I.toInt? (env "n") = some (2 * h) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
    rw [hkn] at h1
    exact Option.some.inj h1
  subst hnn
  have eh : I.toInt? (env "n" * 2⁻¹) = some h := by rw [← hn2]; exact hkh
  have e1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have h2ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule19_nondegenerate.body →
      ((h < 0 → ¬w = 0) ∧ (q < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0)) ∧ (q < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0) := by
    intro w hd
    simp [rule19_nondegenerate, Defined, eval, hkh, hkp, hkn] at hd
    exact ⟨hd.1.1, hd.1.2.2⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBody w hw
    simp [Defined, eval, hkp, eh, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨h1, h2⟩, h1, h3⟩ | exact ⟨⟨h1, h2⟩, h3⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hBody w hw
    have g2 : q + 1 < 0 → ¬(env "a1" + env "b1" * w ^ h) = 0 := fun hh => h2 (by omega)
    have g3 : q + 1 < 0 → ¬(env "a2" + env "b2" * w ^ h) = 0 := fun hh => h3 (by omega)
    have hW' := hW
    simp only [ne_eq, mul_eq_zero, not_or] at hW'
    simp [rule19_nondegenerate, Defined, eval, recEnv, hkp, eh, e1, Toolkit.toInt_neg_one, h2ne]
    first | exact ⟨⟨⟨h1, g2⟩, h1, g3⟩, hW'⟩ | exact ⟨⟨⟨⟨h1, g2⟩, h1, g3⟩, hW'⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rule19_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hT, hA⟩, hB⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ h := by
      by_cases hh : h < 0
      · exact Or.inl (hT hh)
      · exact Or.inr (by omega)
    have hA0 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hA hh)
      · exact Or.inr (by omega)
    have hB0 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q := by
      by_cases hh : q < 0
      · exact Or.inl (hB hh)
      · exact Or.inr (by omega)
    have hA1 : (env "a1" + env "b1" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hA0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hB1 : (env "a2" + env "b2" * t ^ h) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hB0 with hh | hh
      · exact Or.inl hh
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q) t := by
      convert hΦ using 1
      simp [eval, hkp, eh, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rule19_nondegenerate.body = (env "a1" + env "b1" * t ^ h) ^ q * (env "a2" + env "b2" * t ^ h) ^ q * (env "c" + env "d" * (t ^ h) ^ 2) := by
      simp [rule19_nondegenerate, eval, hkh, hkp, hkn]
      rw [show (2 * h) = h * 2 by ring, zpow_mul]
      norm_cast
      try simp
    set W := ((env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)))⁻¹ with hW_def
    have hWW : (env "b1" * env "b2" * (env "n" * (env "p" + 1) + 1)) * W = 1 := by rw [hW_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (recEnv env (rule19_nondegenerate.integrals.map (·.1)) Φ "x" w) rule19_nondegenerate.result) =
        fun w => env "d" * w * (env "a1" + env "b1" * w ^ h) ^ (q + 1) * (env "a2" + env "b2" * w ^ h) ^ (q + 1) * W + (-1 * (env "a1" * env "a2" * env "d" + -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1))) * W * Φ "I1" w := by
      funext w
      simp [rule19_nondegenerate, eval, recEnv, hkp, eh, e1, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow h t hx
    have hU1d : HasDerivAt (fun w => (env "a1" + env "b1" * w ^ h)) (env "b1" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU2d : HasDerivAt (fun w => (env "a2" + env "b2" * w ^ h)) (env "b2" * ((h : 𝕜) * t ^ (h - 1))) t := (hY.const_mul _).const_add _
    have hU1p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hU1d
    have hU2p := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB1) hU2d
    have hX : HasDerivAt (fun w => env "d" * w) (env "d" * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hU1p).mul hU2p).mul_const W).add (hΦ'.const_mul ((-1 * (env "a1" * env "a2" * env "d" + -1 * env "b1" * env "b2" * env "c" * (env "n" * (env "p" + 1) + 1))) * W))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (h : 𝕜) * t ^ (h - 1) * t = (h : 𝕜) * t ^ h := by
      rcases em (h = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ h - 1 := by
          by_cases hh : h < 0
          · exact Or.inl (hT hh)
          · exact Or.inr (by omega)
        rw [show t ^ h = t ^ (h - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a1" + env "b1" * t ^ h) ^ q = U1q
    generalize (env "a2" + env "b2" * t ^ h) ^ q = U2q
    generalize t ^ (h - 1) = T1 at k1 ⊢
    generalize t ^ h = Y at k1 ⊢
    clear_value W
    simp only [h_n, h_p] at hWW ⊢
    push_cast
    linear_combination (U1q * U2q * W * env "d" * ((q : 𝕜) + 1) * (2 * Y * env "b1" * env "b2" + env "a1" * env "b2" + env "a2" * env "b1")) * k1 +
      (U1q * U2q * W * Y * env "d" * ((h : 𝕜) * (q : 𝕜) + (h : 𝕜) + 1)) * hab + (U1q * U2q * (Y ^ 2 * env "d" + env "c")) * hWW

theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := rubi1133r16Nondeg_holds Interp.real

theorem rule19_nondegenerate_complex : rule19_nondegenerate.Holds .complex := rubi1133r16Nondeg_holds Interp.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (c + d x^n)/(a + b x^n) for n < 0, when a ≠ 0 -/
def rule17_binomialRatioNegativePowerNondegenerate : CRule where
  id := "integration.binomial_ratio_negative_power_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.int 1) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .gt (.int 0) (.var "n"),
    .ne (.var "a") (.int 0)]
  priority := 9113
  description := "∫ (c + d x^n)/(a + b x^n) for n < 0, when a ≠ 0"
  provenance := S1.Helpers.integrationRec93_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem binomRatioNondeg_holds (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule17_binomialRatioNegativePowerNondegenerate.conditions rule17_binomialRatioNegativePowerNondegenerate.body rule17_binomialRatioNegativePowerNondegenerate.result rule17_binomialRatioNegativePowerNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule17_binomialRatioNegativePowerNondegenerate])
  simp [Cond.Holds, Defined, eval] at hN0
  have hA0 := hc (.ne (.var "a") (.int 0)) (by simp [rule17_binomialRatioNegativePowerNondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hg := hc (.gt (.int 0) (.var "n")) (by simp [rule17_binomialRatioNegativePowerNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule17_binomialRatioNegativePowerNondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : j < 0 := by
    simp only [Cond.Holds, Defined, eval, true_and] at hg
    rw [h_n] at hg
    have h' : I.lt ((j : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have em : I.toInt? (-1 * env "n") = some (-j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em' : I.toInt? (-env "n") = some (-j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule17_binomialRatioNegativePowerNondegenerate.body →
      w ≠ 0 ∧ env "a" + env "b" * w ^ j ≠ 0 := by
    intro w h
    simp [rule17_binomialRatioNegativePowerNondegenerate, Defined, eval, hk_n, Toolkit.toInt_neg_one, hj] at h
    first | exact ⟨h.1, h.2⟩ | exact ⟨h.1.1, h.2⟩ | tauto
  have hBne : ∀ w : 𝕜, w ≠ 0 → env "a" + env "b" * w ^ j ≠ 0 → env "b" + env "a" * (w ^ j)⁻¹ ≠ 0 := by
    intro w hw hA h
    apply hA
    have hT : w ^ j ≠ 0 := zpow_ne_zero _ hw
    have e : env "a" + env "b" * w ^ j = (env "b" + env "a" * (w ^ j)⁻¹) * w ^ j := by
      field_simp
      try ring
    rw [e, h, zero_mul]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule17_binomialRatioNegativePowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hAw⟩ := hBody w hw
    simp [Defined, eval, em, em', Toolkit.toInt_neg_one]
    first | exact hBne w hw0 hAw | exact ⟨fun _ => hw0, hBne w hw0 hAw⟩ | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rule17_binomialRatioNegativePowerNondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, hA0]
  · simp only [rule17_binomialRatioNegativePowerNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hAt⟩ := hBody t hF.self_of_nhds
    have hBt := hBne t ht0 hAt
    have hTt : t ^ j ≠ 0 := zpow_ne_zero _ ht0
    have hfun : (fun w => eval I (recEnv env (rule17_binomialRatioNegativePowerNondegenerate.integrals.map (·.1)) Φ "x" w) rule17_binomialRatioNegativePowerNondegenerate.result) =
        fun w => (((env "c" * w) * (env "a")⁻¹) + ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "a")⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rule17_binomialRatioNegativePowerNondegenerate, eval, recEnv, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hasDerivAt_id' t).const_mul _).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rule17_binomialRatioNegativePowerNondegenerate, eval, hk_n, em, em', Toolkit.toInt_neg_one]
    have hAt1 : env "b" * t ^ j + env "a" ≠ 0 := by rwa [add_comm] at hAt
    have hAt2 : t ^ j * env "b" + env "a" ≠ 0 := by rwa [add_comm, mul_comm] at hAt
    first | (field_simp; ring) | (field_simp [hAt, hAt1, hAt2, hBt, hTt, hA0]; ring) | (trace_state; sorry)

theorem rule17_binomialRatioNegativePowerNondegenerate_real : rule17_binomialRatioNegativePowerNondegenerate.Holds .real :=
  binomRatioNondeg_holds Interp.real Interp.real_lt_rat

theorem rule17_binomialRatioNegativePowerNondegenerate_complex : rule17_binomialRatioNegativePowerNondegenerate.Holds .complex :=
  binomRatioNondeg_holds Interp.complex Interp.complex_lt_rat

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.integrationRec96_migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec96_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec96_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_1_3_3_r18 with NeQ[d, 0]; NeQ[p, 0] -/
def rule21_nondegenerate : CRule where
  id := "integration.rubi_1_1_3_3_r18_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0), .int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9141
  description := "rubi_1_1_3_3_r18 with NeQ[d, 0]; NeQ[p, 0]"
  provenance := Helpers.integrationRec96_migrated "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1133r18Nondeg_holds (I : Interp 𝕜) [CharZero 𝕜] :
    AntiderivRecHolds I "x" rule21_nondegenerate.conditions rule21_nondegenerate.body rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rule21_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN3 := hc (.ne (.var "d") (.int 0)) (by simp [rule21_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN3
  have hN4 := hc (.ne (.var "p") (.int 0)) (by simp [rule21_nondegenerate])
  simp [Cond.Holds, Defined, eval, Toolkit.toInt_two] at hN4
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rule21_nondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule21_nondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e_n1 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0)) (by simp [rule21_nondegenerate])
  simp [Cond.Holds, Defined, eval] at heq
  have hk2 : k = 2 := by
    have hz : ((j * (k - 1) + 1 : ℤ) : 𝕜) = 0 := by push_cast; rw [← h_n, ← h_p]; linear_combination heq
    have hz' : j * (k - 1) = -1 := by have := (Int.cast_eq_zero.mp hz); omega
    have hp0 : k ≠ 0 := by
      intro h0; apply hN4; rw [h_p, h0]; simp
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hz' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have em1 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have em1' : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk1 : ¬ (k - 1 < 0) := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rule21_nondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, em1, em1', hk1] at hw ⊢ <;> first | exact hw | exact hw.1.1 | exact ⟨hw.2.1, hw.2.2⟩ | exact ⟨hw.1.1, hw.2.1, hw.2.2⟩ | (simp [em1, em1', hk1] at hw ⊢; tauto) | (simp [em1, em1', hk1]; tauto)
  · filter_upwards [hF] with w hw
    simp [rule21_nondegenerate, Defined, eval, recEnv, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, hN0, hN3, hN4] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rule21_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rule21_nondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (recEnv env (rule21_nondegenerate.integrals.map (·.1)) Φ "x" w) rule21_nondegenerate.result) =
        fun w => (((env "b" * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rule21_nondegenerate, eval, recEnv, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rule21_nondegenerate, eval, hk_n, hk_p, em1, em1', Toolkit.toInt_neg_one]
    rw [hk2] at *
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at *
    first | (field_simp; ring) | (trace_state; sorry)

theorem rule21_nondegenerate_real : rule21_nondegenerate.Holds .real := rubi1133r18Nondeg_holds Interp.real

theorem rule21_nondegenerate_complex : rule21_nondegenerate.Holds .complex := rubi1133r18Nondeg_holds Interp.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.3 #1: rewriting as the same integral. -/
theorem rubi1133r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi1133r1_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi1133r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.3.3 #2: `(a + b x^n)^p (c + d x^n)^q = x^(n (p + q)) (b + a x^(-n))^p (d + c x^(-n))^q`
for integers `p` and `q`. -/
theorem rule2_fractional_real : rule2.HoldsF .real := by
  change AntiderivRecHoldsF Interp.real PowerExt.real "x" rule2.conditions
    rule2.body rule2.result
      rule2.integrals
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "q" = q at *
  simp only [Toolkit.real_pow_eq, Toolkit.real_powDefined_iff] at *
  obtain ⟨-, ⟨k, hk⟩, ⟨l, hl⟩, -⟩ := hcs
  rw [Interp.real.toInt?_eq] at hk hl
  subst hk hl
  obtain ⟨⟨hX, hA⟩, -, hC⟩ := hF
  have hP := hX.and (hA.and hC)
  rw [show (k : ℝ) + l = ((k + l : ℤ) : ℝ) by push_cast; ring]
  refine ⟨⟨⟨hP.mono fun x h => def_mul (k + l) h.1, hP.mono fun x h => S1_1_3.def_neg h.1,
    hP.mono fun x h => Or.inr ⟨S1_1_3.flip_ne h.1 (Toolkit.base_ne_zero_of_powDefined h.2.1), k, rfl⟩⟩,
    hP.mono fun x h => S1_1_3.def_neg h.1,
    hP.mono fun x h => Or.inr ⟨S1_1_3.flip_ne h.1 (Toolkit.base_ne_zero_of_powDefined h.2.2), l, rfl⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have h0 := hP.self_of_nhds.1
  rw [Toolkit.section1StatedRewrites_pow_mul_int (k + l) h0, Toolkit.flip_eq a b h0, Toolkit.flip_eq c d h0]
  simp only [Real.rpow_intCast]
  exact S1_1_3.flip_id k l (Toolkit.npow_inv h0).2

end

section
open OSR OSR.Calculus

/-- `r1133c18` with the condition `b ≠ 0`. -/
def rule18_nondegenerate : CRule :=
  { Toolkit.r1133c18 with
    id := Toolkit.r1133c18.id ++ "_nondegenerate"
    conditions := Toolkit.r1133c18.conditions ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.3 #18: rewriting as another integral. -/
theorem r1133c18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule18_nondegenerate.conditions
      rule18_nondegenerate.body
        rule18_nondegenerate.result
      rule18_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule18_nondegenerate, Toolkit.r1133c18, CondF, DefinedF,
    evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp'
    (f := fun v => a + b * P.pow v n) hd1.self_of_nhds (((K.hasDerivAt_comp' (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : n * (p + 1) + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rule18_nondegenerate_fractional_real : rule18_nondegenerate.HoldsF .real :=
  r1133c18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule18_nondegenerate_fractional_complex : rule18_nondegenerate.HoldsF .complex
  :=
  r1133c18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.Statements.ratio _root_.OSR.Toolkit.Statements.offset _root_.OSR.Toolkit.Statements.combine
  _root_.OSR.Toolkit.Statements.increment _root_.OSR.Toolkit.Statements.monomial _root_.OSR.Toolkit.Statements.factor
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #10: one antiderivative factor, when the remaining integral vanishes. -/
theorem rubi1133r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
      rule13_nondegenerate.result := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ha⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).const_mul (c * a⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_add_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (U * y) * hrel

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  rubi1133r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
  rubi1133r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #8: one antiderivative factor, when `n (p + q + 2) + 1 = 0`. -/
theorem rubi1133r8Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivHoldsUnderF I P "x" rule10_nondegenerate.conditions
      rule10_nondegenerate.body
      rule10_nondegenerate.result := by
  intro env hcs t hF
  simp [rule10_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, h1, h2, ⟨ha, hc⟩⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul ((a * c)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (-U * V * (y * (a * d + b * c) + y ^ 2 * b * d)) * h1 + (U * V * n * y) * h2

theorem rule10_nondegenerate_fractional_real : rule10_nondegenerate.HoldsF .real :=
  rubi1133r8Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_nondegenerate_fractional_complex : rule10_nondegenerate.HoldsF .complex :=
  rubi1133r8Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #5: raising the exponent of `a + b x^n`, when `n (p + q + 1) + 1 = 0`. -/
theorem rubi1133r5Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, -, ⟨⟨ha, hn0⟩, hp⟩, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hC.self_of_nhds)).const_mul (-(a * n * (p + 1))⁻¹)).add
    (h1.const_mul (-(c * q * (a * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (U * V * (a + b * y) * (c + d * y)) * hrel

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi1133r5Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi1133r5Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #9: raising the exponent of `a + b x^n`, when `n (p + q + 2) + 1 = 0`. -/
theorem rubi1133r9Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule12_nondegenerate.conditions
      rule12_nondegenerate.body
      rule12_nondegenerate.result rule12_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule12_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, -, -, ⟨⟨ha, hn0⟩, hp⟩, hr⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-(b * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))).add (h1.const_mul
    ((b * c + n * (p + 1) * (b * c + -(a * d))) * (a * n * (p + 1) * (b * c + -(a * d)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  linear_combination (U * V * b * d * y * (a + b * y)) * hrel

theorem rule12_nondegenerate_fractional_real : rule12_nondegenerate.HoldsF .real :=
  rubi1133r9Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule12_nondegenerate_fractional_complex : rule12_nondegenerate.HoldsF .complex :=
  rubi1133r9Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- #18: one division step by `c + d x^n`. -/
theorem rubi1133r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions
      rule21_nondegenerate.body
      rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule21_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hC0 := K.ne_of_closed_neg_one hC.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d⁻¹)).add (h2.const_mul (-((b * c + -(a * d)) * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real :=
  rubi1133r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF .complex :=
  rubi1133r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- #11: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`, when the remaining integral
vanishes. -/
theorem rubi1133r11Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivHoldsUnderF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body
      rule14_nondegenerate.result := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, h2, ha1, ha2⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, ?_⟩
  have h := (((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (c * (a1 * a2)⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  field_simp
  rw [← hzD, ← hzF]
  linear_combination (U * V * y ^ 2) * h2 - (U * V * c * y * (1 + (p + 1) * N)) * h1

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  rubi1133r11Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  rubi1133r11Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

/-- #16: two binomials in `x^(n / 2)` with product `a1 a2 + b1 b2 x^n`. -/
theorem rubi1133r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body
      rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d,
    env "n" = n, env "p" = p, env "non2" = non2 at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h1, -, ⟨hb1, hb2⟩, hs⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by field_simp
  simp only [hN2] at *
  obtain ⟨⟨⟨hN, hD⟩, -, hF⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hDi
  have hFi := hF.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hFi
  have hy : P.pow t (2 * N) = P.pow t N ^ 2 := by
    have h := (combine t N N 1 hN.self_of_nhds hN.self_of_nhds).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h
    rw [h, zpow_one, sq]
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hDi.self_of_nhds)).mul
    (K.hasDerivAt_binomial hN.self_of_nhds hFi.self_of_nhds)).const_mul
    (d * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹)).add (hΦ.const_mul
    ((b1 * b2 * c * (2 * N * (p + 1) + 1) + -(a1 * a2 * d)) * (b1 * b2 * (2 * N * (p + 1) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hy, K.pow_add_one p hD0, K.pow_add_one p hF0]
  generalize P.pow (a1 + b1 * P.pow t N) p = U
  generalize P.pow (a2 + b2 * P.pow t N) p = V
  generalize P.pow t N = y at *
  generalize hzD : a1 + b1 * y = Dz at hD0 ⊢
  generalize hzF : a2 + b2 * y = Fz at hF0 ⊢
  generalize hs' : 2 * N * (p + 1) + 1 = s at hs ⊢
  field_simp
  rw [← hzD, ← hzF, ← hs']
  linear_combination (-U * V * d * y * (1 + (p + 1) * N)) * h1

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi1133r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi1133r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
theorem r1133c3_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivSubstHoldsF I P "x" rule3.conditions rule3.body
      rule3.result rule3.integrals rule3.substs := by
  intro env hcs t hF
  simp [rule3, CondF, DefinedF, evalF, substEnvF, substAtF] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  simp only [e1, K.pow_int] at *
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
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

theorem rule3_fractional_real : rule3.HoldsF .real :=
  r1133c3_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule3_fractional_complex : rule3.HoldsF .complex :=
  r1133c3_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- `rule15` where the denominators of the result are not zero. -/
def rule15_nondegenerate : CRule := {rule15 with
  id := rule15.id ++ "_nondegenerate"
  conditions := rule15.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rule15_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule15_nondegenerate.conditions rule15_nondegenerate.body
        rule15_nondegenerate.result rule15_nondegenerate.integrals := by
  refine L.reduction (derivative% rule15_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15_nondegenerate, rule15, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨H9, hp2.1⟩, ⟨⟨⟨H9, hp2.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (H8)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (H8)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule15_nondegenerate_fractional_real : rule15_nondegenerate.HoldsF .real :=
    rule15_nondegenerate_reduction Laws.real

theorem rule15_nondegenerate_fractional_complex : rule15_nondegenerate.HoldsF .complex :=
    rule15_nondegenerate_reduction Laws.complex

/-- `rule16` where the denominators of the result are not zero. -/
def rule16_nondegenerate : CRule := {rule16 with
  id := rule16.id ++ "_nondegenerate"
  conditions := rule16.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rule16_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule16_nondegenerate.conditions rule16_nondegenerate.body
        rule16_nondegenerate.result rule16_nondegenerate.integrals := by
  refine L.reduction (derivative% rule16_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16_nondegenerate, rule16, List.cons_append, List.nil_append, Conds, CondVal, Doms,
    Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, Smooth] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "non2" = non2, env "p" = p, env "a2" = a2,
      env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩, ⟨⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H5)) (H2)) (H6)) (H9))
          (H10)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H5)) (H2))
          (H6)) (H9)) (H10)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule16_nondegenerate_fractional_real : rule16_nondegenerate.HoldsF .real :=
    rule16_nondegenerate_reduction Laws.real

theorem rule16_nondegenerate_fractional_complex : rule16_nondegenerate.HoldsF .complex :=
    rule16_nondegenerate_reduction Laws.complex

end

end OSR.Rubi.S1_1_3_3

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePower_complex : OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePower.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePowerNondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePower, OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePowerNondegenerate, OSR.Toolkit.Statements.Helpers.detBC, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul]) (by simp)
    OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePowerNondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePower_real : OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePower.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePowerNondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePower, OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePowerNondegenerate, OSR.Toolkit.Statements.Helpers.detBC, OSR.Toolkit.Statements.Helpers.integrationRec_v, OSR.Toolkit.Statements.Helpers.integrationRec_add, OSR.Toolkit.Statements.Helpers.integrationRec_mul]) (by simp)
    OSR.Rubi.S1_1_3_3.rule17_binomialRatioNegativePowerNondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule18_fractional_complex : OSR.Rubi.S1_1_3_3.rule18.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule18, OSR.Rubi.S1_1_3_3.rule18_nondegenerate, OSR.Toolkit.r1133c18]) (by simp)
    OSR.Rubi.S1_1_3_3.rule18_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule18_fractional_real : OSR.Rubi.S1_1_3_3.rule18.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule18_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule18, OSR.Rubi.S1_1_3_3.rule18_nondegenerate, OSR.Toolkit.r1133c18]) (by simp)
    OSR.Rubi.S1_1_3_3.rule18_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule13_complex : OSR.Rubi.S1_1_3_3.rule13.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule13, OSR.Rubi.S1_1_3_3.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule13_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule13_fractional_complex : OSR.Rubi.S1_1_3_3.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule13, OSR.Rubi.S1_1_3_3.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule13_fractional_real : OSR.Rubi.S1_1_3_3.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule13, OSR.Rubi.S1_1_3_3.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule13_real : OSR.Rubi.S1_1_3_3.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule13_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule13, OSR.Rubi.S1_1_3_3.rule13_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule13_nondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule14_complex : OSR.Rubi.S1_1_3_3.rule14.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule14, OSR.Rubi.S1_1_3_3.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule14_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule14_fractional_complex : OSR.Rubi.S1_1_3_3.rule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule14, OSR.Rubi.S1_1_3_3.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule14_fractional_real : OSR.Rubi.S1_1_3_3.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule14, OSR.Rubi.S1_1_3_3.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule14_real : OSR.Rubi.S1_1_3_3.rule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "a1") (.var "a2")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule14, OSR.Rubi.S1_1_3_3.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a1") (.var "a2")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b1")) (.var "b2")) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h2 := h (.ne (.var "a1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      have h3 := h (.ne (.var "a2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule14_nondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule19_listRule16_complex : OSR.Rubi.S1_1_3_3.rule19_listRule16.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16, OSR.Rubi.S1_1_3_3.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule19_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule19_listRule16_fractional_complex : OSR.Rubi.S1_1_3_3.rule19_listRule16.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16, OSR.Rubi.S1_1_3_3.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule19_listRule16_fractional_real : OSR.Rubi.S1_1_3_3.rule19_listRule16.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16, OSR.Rubi.S1_1_3_3.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule19_listRule16_real : OSR.Rubi.S1_1_3_3.rule19_listRule16.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b1") (.var "b2")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16, OSR.Rubi.S1_1_3_3.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h3 := h (.ne (.var "b1") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h5 := h (.ne (.var "b2") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule19_listRule16])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule19_nondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule21_listRule18_complex : OSR.Rubi.S1_1_3_3.rule21_listRule18.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule21_listRule18, OSR.Rubi.S1_1_3_3.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule21_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule21_listRule18_fractional_complex : OSR.Rubi.S1_1_3_3.rule21_listRule18.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule21_listRule18, OSR.Rubi.S1_1_3_3.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule21_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule21_listRule18_fractional_real : OSR.Rubi.S1_1_3_3.rule21_listRule18.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule21_listRule18, OSR.Rubi.S1_1_3_3.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule21_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule21_listRule18_real : OSR.Rubi.S1_1_3_3.rule21_listRule18.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule21_nondegenerate) rfl []
    (by simp [OSR.Rubi.S1_1_3_3.rule21_listRule18, OSR.Rubi.S1_1_3_3.rule21_nondegenerate]) (by simp)
    OSR.Rubi.S1_1_3_3.rule21_nondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule7_complex : OSR.Rubi.S1_1_3_3.rule7.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule7, OSR.Rubi.S1_1_3_3.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule7_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule7_fractional_complex : OSR.Rubi.S1_1_3_3.rule7.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule7, OSR.Rubi.S1_1_3_3.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule7_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule7_fractional_real : OSR.Rubi.S1_1_3_3.rule7.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule7, OSR.Rubi.S1_1_3_3.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule7_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule7_real : OSR.Rubi.S1_1_3_3.rule7.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule7_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)), (.ne (.app2 .mul (.var "a") (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule7, OSR.Rubi.S1_1_3_3.rule7_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h2 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule7])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule7_nondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule10_complex : OSR.Rubi.S1_1_3_3.rule10.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_1_3_3.rule10_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule10, OSR.Rubi.S1_1_3_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule10_nondegenerate_complex

theorem OSR.Rubi.S1_1_3_3.rule10_fractional_complex : OSR.Rubi.S1_1_3_3.rule10.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule10_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule10, OSR.Rubi.S1_1_3_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule10_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule10_fractional_real : OSR.Rubi.S1_1_3_3.rule10.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule10_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule10, OSR.Rubi.S1_1_3_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule10_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule10_real : OSR.Rubi.S1_1_3_3.rule10.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule10_nondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "c")) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule10, OSR.Rubi.S1_1_3_3.rule10_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "q") (.int 1)))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule10])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule10_nondegenerate_real

theorem OSR.Rubi.S1_1_3_3.rule12_fractional_complex : OSR.Rubi.S1_1_3_3.rule12.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_1_3_3.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule12, OSR.Rubi.S1_1_3_3.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h2 := h (.or (.gt (.int (-1)) (.var "p")) (.ge (.var "q") (.int (-1)))) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h3 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h9 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_1_3_3.rule12_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_1_3_3.rule12_fractional_real : OSR.Rubi.S1_1_3_3.rule12.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_1_3_3.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule12, OSR.Rubi.S1_1_3_3.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h2 := h (.or (.gt (.int (-1)) (.var "p")) (.ge (.var "q") (.int (-1)))) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h3 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h9 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule12_nondegenerate_fractional_real

theorem OSR.Rubi.S1_1_3_3.rule12_real : OSR.Rubi.S1_1_3_3.rule12.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_1_3_3.rule12_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0))]
    (by simp [OSR.Rubi.S1_1_3_3.rule12, OSR.Rubi.S1_1_3_3.rule12_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h2 := h (.or (.gt (.int (-1)) (.var "p")) (.ge (.var "q") (.int (-1)))) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h3 := h (.ne (.var "p") (.int (-1))) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h6 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h7 := h (.ne (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      have h9 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_1_3_3.rule12])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_1_3_3.rule12_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_1_3_3

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_linear [CharZero 𝕜] (L : NearLaws I P) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, -, -, -, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  replace h1 := h1.resolve_left (Laws.not_int 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 1 * 3⁻¹) (-1) 1 h1 rfl (by push_cast; norm_num) rfl
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.pow_ne h1
  have h5 := L.pow_ne p1.1
  refine ⟨⟨⟨Or.inr p1.1, h5⟩, Or.inr p1.1, mul_ne_zero h5 h2⟩, ⟨hd, hd⟩, ?_⟩
  rw [p1.2, zpow_neg_one, zpow_one]
  generalize P.pow (a + b * x ^ 2) (2 * 3⁻¹) = X at *
  field_simp
  ring

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_linear NearLaws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_linear NearLaws.complex

end

end OSR.Rubi.S1_1_3_3
