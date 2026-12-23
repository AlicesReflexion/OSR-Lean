module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Export
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C4.S4.Lemmas
public import OSR.Rubi.C4.S4_1.Lemmas
public import OSR.Rubi.C4.S4_1_3_1.Stated
public import OSR.Rubi.C4.S4_1_4_1.Stated
public import OSR.Rubi.C4.S4_1_4_2.Stated
public import OSR.Rubi.C4.S4_1_6.Proofs2
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Sine
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrigReduction
public import OSR.Toolkit.Trigonometric
public import OSR.Toolkit.TrigonometricValues
public import OSR.Toolkit.WeakerConditions
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S4_1_4_2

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
       all_goals first | (apply _root_.OSR.Rubi.S4_1_6.nearNonzero; fun_prop; norm_num) | filter_upwards with w; simp))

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
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_4_2_r13 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 12731
  description := "RUBI 4.1.4.2 #13"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):13" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#13"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13_nondegenerate.conditions rule13_nondegenerate.body rule13_nondegenerate.result rule13_nondegenerate.integrals
  refine openDerivative _ (explicitPart rule13_nondegenerate.result) (rule13_nondegenerate.integrals.head!.2)
    (coefficient rule13_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have h0 := hF.self_of_nhds
  trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := ((((env "a")*(env "A"))+((-1*(env "b"))*(env "B")))+((env "a")*(env "C")))*((((env "f")*(((env "b")*(env "c"))+((-1*(env "a"))*(env "d"))))*((2*(km:ℝ))+1)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule13_nondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule13_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [Toolkit.real_zpow_add_one_of hu]
    rw [Trig4142.cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_4_2_r14 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.app2 .add (.var "A") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "n", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 13013
  description := "RUBI 4.1.4.2 #14"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):14" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#14"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals
  refine openDerivative _ (explicitPart rule14_nondegenerate.result) (rule14_nondegenerate.integrals.head!.2)
    (coefficient rule14_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have h0 := hF.self_of_nhds
  trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := (env "a")*((env "A")+(env "C"))*((((env "f")*(((env "b")*(env "c"))+((-1*(env "a"))*(env "d"))))*((2*(km:ℝ))+1)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule14_nondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule14_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [Toolkit.real_zpow_add_one_of hu]
    rw [Trig4142.cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_4_2_r19 with non-degeneracy conditions (numerically checked) -/
def rule19_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int 2))))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 13103
  description := "RUBI 4.1.4.2 #19"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):19" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#19"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rule19_nondegenerate_real : rule19_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule19_nondegenerate.conditions rule19_nondegenerate.body rule19_nondegenerate.result rule19_nondegenerate.integrals
  refine openDerivative _ (explicitPart rule19_nondegenerate.result) (rule19_nondegenerate.integrals.head!.2)
    (coefficient rule19_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc3
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have hmpos : 0 < km := by exact_mod_cast hc3
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(((((env "c")^2)*(env "C"))+(((-1*(env "B"))*(env "c"))*(env "d")))+((env "A")*((env "d")^2)))*(((((env "d")*(env "f"))*((kn:ℝ)+1))*(((env "c")^2)+(-1*((env "d")^2)))))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule19_nondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule19_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    have hpred : (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=(env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)*(env "a"+env "b"*Real.sin (env "e"+env "f"*t)) := by
      simpa using (Toolkit.real_zpow_add_one_of (x := (env "a"+env "b"*Real.sin (env "e"+env "f"*t))) (m := km-1) (by omega))
    rw [hpred, Toolkit.real_zpow_add_one_of hv]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_4_2_r20 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0)]
  priority := 12871
  description := "RUBI 4.1.4.2 #20"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):20" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#20"

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 OSR.SymDeriv OSR.BinomialProducts Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
local macro "trigDomain" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1000000 in
theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals
  refine openDerivative _ (explicitPart rule20_nondegenerate.result) (rule20_nondegenerate.integrals.head!.2)
    (coefficient rule20_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc3
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have hmpos : 0 < km := by exact_mod_cast hc3
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*((((env "c")^2)*(env "C"))+((env "A")*((env "d")^2)))*(((((env "d")*(env "f"))*((kn:ℝ)+1))*(((env "c")^2)+(-1*((env "d")^2)))))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule20_nondegenerate.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule20_nondegenerate, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    have hpred : (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=(env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)*(env "a"+env "b"*Real.sin (env "e"+env "f"*t)) := by
      simpa using (Toolkit.real_zpow_add_one_of (x := (env "a"+env "b"*Real.sin (env "e"+env "f"*t))) (m := km-1) (by omega))
    rw [hpred, Toolkit.real_zpow_add_one_of hv]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^(km-1)=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_1_4_2_r1 with non-degeneracy conditions (numerically checked) -/
def rule1_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13012
  description := "RUBI 4.1.4.2 #1"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):1" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#1"

/-- integration.rubi_4_1_4_2_r2 with non-degeneracy conditions (numerically checked) -/
def rule2_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13102
  description := "RUBI 4.1.4.2 #2"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):2" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#2"

/-- integration.rubi_4_1_4_2_r3 with non-degeneracy conditions (numerically checked) -/
def rule3_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1)))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 12870
  description := "RUBI 4.1.4.2 #3"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):3" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#3"

/-- integration.rubi_4_1_4_2_r4 with non-degeneracy conditions (numerically checked) -/
def rule4_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .add (.var "m") (.int 2))) (.app2 .mul (.var "C") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.int 1))))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)]
  priority := 12639
  description := "RUBI 4.1.4.2 #4"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):4" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#4"

/-- integration.rubi_4_1_4_2_r7 with non-degeneracy conditions (numerically checked) -/
def rule7_nondegenerate : CRule where
  id := "integration.rubi_4_1_4_2_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .mul (.var "a") (.var "C"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n")) (.int 2))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.var "B") (.var "d"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C")) (.app2 .add (.app2 .mul (.int 3) (.var "m")) (.app2 .mul (.int (-1)) (.var "n")))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .or (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)),
    .or (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 18652
  description := "RUBI 4.1.4.2 #7"
  provenance := migrated "rubi:4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2):7" "4 Trig functions/4.1 Sine/4.1.4.2 (a+b sin)^m (c+d sin)^n (A+B sin+C sin^2).m#7"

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

theorem rule2_nondegenerate_real : rule2_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule2_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.real, hkm, hkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "a" - env "b" * Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) = fun w => -(env "C") * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule2_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "C" * (Real.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rule2_nondegenerate, eval, Interp.real, hkm, hkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Real.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rule2_nondegenerate_complex : rule2_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule2_nondegenerate.conditions rule2_nondegenerate.body
    rule2_nondegenerate.result rule2_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  have hrel : env "A" * env "b" ^ 2 + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rule2_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule2_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule2_nondegenerate, Defined, eval, Interp.complex, hkm, hkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rule2_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rule2_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "a" - env "b" * Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule2_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule2_nondegenerate.result) = fun w => -(env "C") * (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule2_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval Interp.complex (Function.update env "x" t) rule2_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "C" * (Complex.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rule2_nondegenerate, eval, Interp.complex, hkm, hkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = -(env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Complex.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rule1_nondegenerate_real : rule1_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule1_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.real, hkm, hkn, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval Interp.real (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "B" * Real.sin (env "e" + env "f" * t) + env "C" *
            (Real.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rule1_nondegenerate, eval, Interp.real, hkm, hkn, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Real.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

theorem rule1_nondegenerate_complex : rule1_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule1_nondegenerate.conditions rule1_nondegenerate.body
    rule1_nondegenerate.result rule1_nondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.pow (.var "b") (.int 2)) (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] using h
  have hrel : env "A" * env "b" ^ 2 - env "a" * env "b" * env "B" + env "a" ^ 2 * env "C" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [rule1_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkm] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkm, hkn] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule1_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) ∧
          (k < 0 → env "c" + env "d" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule1_nondegenerate, Defined, eval, Interp.complex, hkm, hkn, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1, hkn] at h ⊢
    tauto
  · filter_upwards with w
    simp [rule1_nondegenerate, Defined, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb]
  · simp only [rule1_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
        (env "b" * env "B" - env "a" * env "C" + env "b" * env "C" *
        Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, hkn, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule1_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule1_nondegenerate.result) = fun w => (env "b" ^ 2)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule1_nondegenerate, eval, recEnv, Interp.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hEF : eval Interp.complex (Function.update env "x" t) rule1_nondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k *
            (env "A" + env "B" * Complex.sin (env "e" + env "f" * t) + env "C" *
            (Complex.sin (env "e" + env "f" * t)) ^ 2) := by
      simp [rule1_nondegenerate, eval, Interp.complex, hkm, hkn, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    refine (hΦ1'.const_mul _).congr_deriv ?_
    obtain ⟨hA0, -⟩ := hD t hF.self_of_nhds
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      by_cases hm : m < 0
      · exact zpow_add_one₀ (hA0 hm) m
      · lift m to ℕ using (by omega)
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_natCast, pow_succ]
    have hA : env "A" = (env "a" * env "b" * env "B" - env "a" ^ 2 * env "C") / env "b" ^ 2 := by
      field_simp
      linear_combination hrel
    rw [eA, hA]
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ k = Q
    generalize Complex.sin (env "e" + env "f" * t) = Y
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

theorem rule3_nondegenerate_real : rule3_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule3_nondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule3_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        ((((env "b" * env "B") + (((-1) * env "a") * env "C")) *
        ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((((-1) * env "A") * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((env "b" * env "B") *
        ((((env "a") ^ 2 * env "d") + (((env "b") ^ 2 * env "d") * (env "m" + 1))) +
        (((((-1) * env "a") * env "b") * env "c") * (env "m" + 2)))) +
        (((env "b" * env "c") + (((-1) * env "a") * env "d")) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * env "b") * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_nondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((((-1) * 1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w) := by
      funext w
      simp [rule3_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule3_nondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule3_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℝ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℝ) -
        env "A"*env "b"^4*env "c"*P - env "B"*env "a"^2*env "b"^2*env "d"*P*((m : ℤ) : ℝ) -
        env "B"*env "a"^2*env "b"^2*env "d"*P + env "B"*env "a"*env "b"^3*env "c"*P*((m : ℤ) : ℝ) +
        env "B"*env "a"*env "b"^3*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℝ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℝ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rule3_nondegenerate_complex : rule3_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule3_nondegenerate.conditions rule3_nondegenerate.body
    rule3_nondegenerate.result rule3_nondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule3_nondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule3_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule3_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule3_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule3_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule3_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rule3_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        ((((env "b" * env "B") + (((-1) * env "a") * env "C")) *
        ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((((-1) * env "A") * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((env "b" * env "B") *
        ((((env "a") ^ 2 * env "d") + (((env "b") ^ 2 * env "d") * (env "m" + 1))) +
        (((((-1) * env "a") * env "b") * env "c") * (env "m" + 2)))) +
        (((env "b" * env "c") + (((-1) * env "a") * env "d")) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1))))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((((((-1) * env "b") * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule3_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule3_nondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            (((env "A" * (env "b") ^ 2) + ((((-1) * env "a") * env "b") * env "B")) +
            ((env "a") ^ 2 * env "C"))) * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((((-1) * 1) *
            ((((env "b") ^ 2 * (env "m" + 1)) * ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) *
            Φ "I1" w) := by
      funext w
      simp [rule3_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule3_nondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule3_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℂ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℂ) -
        env "A"*env "b"^4*env "c"*P - env "B"*env "a"^2*env "b"^2*env "d"*P*((m : ℤ) : ℂ) -
        env "B"*env "a"^2*env "b"^2*env "d"*P + env "B"*env "a"*env "b"^3*env "c"*P*((m : ℤ) : ℂ) +
        env "B"*env "a"*env "b"^3*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℂ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℂ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rule4_nondegenerate_real : rule4_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
    rule4_nondegenerate.result rule4_nondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule4_nondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule4_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule4_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule4_nondegenerate, Defined, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        (((env "a" * env "C") * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((env "A" * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((((env "b" * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, em1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule4_nondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            ((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C"))) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((1 * ((((env "b") ^ 2 * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rule4_nondegenerate, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule4_nondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule4_nondegenerate, eval, Interp.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℝ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℝ) -
        env "A"*env "b"^4*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℝ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℝ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

theorem rule4_nondegenerate_complex : rule4_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule4_nondegenerate.conditions rule4_nondegenerate.body
    rule4_nondegenerate.result rule4_nondegenerate.integrals
  intro env hc t hF
  have hbfm := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f"))
    (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2))
    (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule4_nondegenerate])
  have hb : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, h0] at hbfm
  have hf : env "f" ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hm1' : env "m" + 1 ≠ 0 := by intro h0; simp [Cond.Holds, Defined, eval, h0] at hbfm
  have hab : env "a" ^ 2 - env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2))
      (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule4_nondegenerate])
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule4_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule4_nondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rule4_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule4_nondegenerate, Defined, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hf,
        hm1'] at h ⊢
    tauto
  · simp only [rule4_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((((env "b" * (env "m" + 1)) *
        (((env "a" * env "C") * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) +
        ((env "A" * env "b") * ((env "a" * env "c") + (((-1) * env "b") * env "d"))))) +
        ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
        (((env "A" * (env "b") ^ 2) * (env "m" + 2)) +
        (env "C" * ((env "a") ^ 2 + ((env "b") ^ 2 * (env "m" + 1)))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((((env "b" * env "C") * env "d") * (env "m" + 1)) *
        ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, em1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule4_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule4_nondegenerate.result) =
            fun w => ((((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) *
            ((env "A" * (env "b") ^ 2) + ((env "a") ^ 2 * env "C"))) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((((env "b") ^ 2 * env "f") * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) +
            ((1 * ((((env "b") ^ 2 * (env "m" + 1)) *
            ((env "a") ^ 2 + ((-1) * (env "b") ^ 2))))⁻¹) * Φ "I1" w) := by
      funext w
      simp [rule4_nondegenerate, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule4_nondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule4_nondegenerate, eval, Interp.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_linear_of (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm1c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hm1'
    have hab' : env "a" ^ 2 + -env "b" ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (env "A"*env "a"*env "b"^3*env "d"*P*((m : ℤ) : ℂ) +
        env "A"*env "a"*env "b"^3*env "d"*P - env "A"*env "b"^4*env "c"*P*((m : ℤ) : ℂ) -
        env "A"*env "b"^4*env "c"*P + env "C"*env "a"^3*env "b"*env "d"*P*((m : ℤ) : ℂ) +
        env "C"*env "a"^3*env "b"*env "d"*P - env "C"*env "a"^2*env "b"^2*env "c"*P*((m : ℤ) : ℂ) -
        env "C"*env "a"^2*env "b"^2*env "c"*P) * hP

end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
end

section
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rule7_nondegenerate_real : rule7_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
    rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rule7_nondegenerate])
  have hn4_1 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_3 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_4 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_1 (by linear_combination (1) * hzb)
  have hdd : env "d" ≠ 0 := by
    intro hzd
    have hmono : env "b"*env "c" = 0 := by linear_combination (1) * hr0 - (env "a") * hzd
    simp [hn4_1, hn4_2] at hmono
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule7_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkk, emm1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule7_nondegenerate, Defined, eval, recEnv, Interp.real, hkm, emk1,
        Toolkit.intValue_real_neg_one] at h hn4_1 hn4_2 hn4_3 hn4_4 hda hdd ⊢
    tauto
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((((env "A" *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (((2 * env "m") + env "n") + 2)))) +
        (((((-1) * env "B") * env "c") * env "d") * ((env "m" + ((-1) * env "n")) + (-1)))) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * env "m") + (((-1) * (env "d") ^ 2) * (env "n" + 1))))) +
        ((env "d" *
        ((((env "A" * env "c") + (env "B" * env "d")) * ((env "m" + env "n") + 2)) +
        ((((-1) * env "c") * env "C") * ((3 * env "m") + ((-1) * env "n"))))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkk, emm1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_nondegenerate.result) =
            fun w => (((((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
            (env "a" * env "C")) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹) +
            ((-1) * (((((2 * env "b") * env "c") * env "d") * ((2 * env "m") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule7_nondegenerate.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule7_nondegenerate, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
        (env "a" *
        env "C")))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn4_4c : (2 * ((m : ℤ) : ℝ)) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_4
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "d"^2 - env "B"*env "b"^2*env "d"^2 +
            env "C"*env "a"*env "b"*env "d"^2) * hP +
            (-env "A"*env "a"*env "c" - 2*env "A"*env "a"*env "d"*S - env "A"*env "b"*env "c"*S -
            2*env "A"*env "b"*env "d"*S^2 - env "A"*env "b"*env "d" - env "B"*env "a"*env "d" -
            2*env "B"*env "b"*env "d"*S - env "C"*env "a"*env "d"*S -
            2*env "C"*env "b"*env "d"*S^2) * hr0 +
            (env "A"*env "c"*env "d" + 2*env "A"*env "d"^2*S + env "B"*env "d"^2 +
            env "C"*env "d"^2*S) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk -
            env "B"*env "b"^2*env "d"^3*Pk*S*((k : ℤ) : ℝ) - env "B"*env "b"^2*env "d"^3*Pk*S +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S) * hP +
            (-env "A"*env "a"*env "c"^2*Pk - env "A"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            3*env "A"*env "a"*env "c"*env "d"*Pk*S -
            env "A"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) - 2*env "A"*env "a"*env "d"^2*Pk*S^2 -
            env "A"*env "b"*env "c"^2*Pk*S - env "A"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℝ) -
            3*env "A"*env "b"*env "c"*env "d"*Pk*S^2 - env "A"*env "b"*env "c"*env "d"*Pk -
            env "A"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℝ) - 2*env "A"*env "b"*env "d"^2*Pk*S^3 -
            env "A"*env "b"*env "d"^2*Pk*S - env "B"*env "a"*env "c"*env "d"*Pk*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "c"*env "d"*Pk - env "B"*env "a"*env "d"^2*Pk*S*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "d"^2*Pk*S - env "B"*env "b"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*Pk*S -
            env "B"*env "b"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) - 2*env "B"*env "b"*env "d"^2*Pk*S^2 -
            env "C"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℝ) -
            env "C"*env "a"*env "c"*env "d"*Pk*S - env "C"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℝ) -
            env "C"*env "a"*env "d"^2*Pk*S^2 -
            env "C"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℝ) -
            2*env "C"*env "b"*env "c"*env "d"*Pk*S^2 -
            env "C"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℝ) - 2*env "C"*env "b"*env "d"^2*Pk*S^3) *
            hr0 + (env "A"*env "c"^2*env "d"*Pk + env "A"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            3*env "A"*env "c"*env "d"^2*Pk*S + env "A"*env "d"^3*Pk*S^2*((k : ℤ) : ℝ) +
            2*env "A"*env "d"^3*Pk*S^2 + env "B"*env "c"*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "B"*env "c"*env "d"^2*Pk + env "B"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "B"*env "d"^3*Pk*S + env "C"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℝ) +
            env "C"*env "c"*env "d"^2*Pk*S + env "C"*env "d"^3*Pk*S^2*((k : ℤ) : ℝ) +
            env "C"*env "d"^3*Pk*S^2) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "A"*env "a"^2*env "d"^2*Pm +
            env "A"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S - env "B"*env "a"*env "b"*env "d"^2*Pm -
            env "B"*env "b"^2*env "c"*env "d"*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^2*Pm*S*((m : ℤ) : ℝ) - env "B"*env "b"^2*env "d"^2*Pm*S +
            env "C"*env "a"^2*env "d"^2*Pm +
            env "C"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S) * hP +
            (-2*env "A"*env "a"*env "c"*Pm*S*((m : ℤ) : ℝ) - 2*env "A"*env "a"*env "c"*Pm*S -
            2*env "A"*env "a"*env "d"*Pm*S^2*((m : ℤ) : ℝ) - 4*env "A"*env "a"*env "d"*Pm*S^2 -
            2*env "A"*env "a"*env "d"*Pm*((m : ℤ) : ℝ) - env "A"*env "a"*env "d"*Pm -
            env "A"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "b"*env "c"*Pm*S^2 -
            env "A"*env "b"*env "c"*Pm*((m : ℤ) : ℝ) - env "A"*env "b"*env "c"*Pm -
            env "A"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℝ) - 2*env "A"*env "b"*env "d"*Pm*S^3 -
            3*env "A"*env "b"*env "d"*Pm*S*((m : ℤ) : ℝ) - 3*env "A"*env "b"*env "d"*Pm*S -
            2*env "B"*env "a"*env "d"*Pm*S*((m : ℤ) : ℝ) - 3*env "B"*env "a"*env "d"*Pm*S -
            2*env "B"*env "b"*env "d"*Pm*S^2*((m : ℤ) : ℝ) - 2*env "B"*env "b"*env "d"*Pm*S^2 -
            env "B"*env "b"*env "d"*Pm + 2*env "C"*env "a"*env "c"*Pm*S*((m : ℤ) : ℝ) -
            3*env "C"*env "a"*env "d"*Pm*S^2 + env "C"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "b"*env "c"*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℝ) - 2*env "C"*env "b"*env "d"*Pm*S^3 +
            env "C"*env "b"*env "d"*Pm*S*((m : ℤ) : ℝ) - env "C"*env "b"*env "d"*Pm*S) * hr0 +
            (-env "A"*env "c"^2*Pm*((m : ℤ) : ℝ) - env "A"*env "c"^2*Pm +
            env "A"*env "c"*env "d"*Pm*S*((m : ℤ) : ℝ) - env "A"*env "c"*env "d"*Pm*S +
            2*env "A"*env "d"^2*Pm*S^2*((m : ℤ) : ℝ) + 2*env "A"*env "d"^2*Pm*S^2 +
            env "B"*env "c"*env "d"*Pm*((m : ℤ) : ℝ) - env "B"*env "c"*env "d"*Pm +
            env "B"*env "d"^2*Pm*S*((m : ℤ) : ℝ) + env "B"*env "d"^2*Pm*S +
            env "C"*env "c"^2*Pm*((m : ℤ) : ℝ) + env "C"*env "c"*env "d"*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "c"*env "d"*Pm*S + env "C"*env "d"^2*Pm*S^2) * hr1
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2 -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2) * hP +
            (-2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            4*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            6*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            4*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2 -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            3*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℝ) -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℝ) -
            2*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2 -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            3*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3 -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S +
            2*env "C"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            3*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            3*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) -
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℝ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℝ) -
            2*env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2) * hr0 +
            (-env "A"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "A"*env "c"^3*env "f"*Pk*Pm -
            env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            2*env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            3*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2 +
            env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((m : ℤ) : ℝ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3 -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm +
            2*env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2 + env "C"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) +
            2*env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            env "C"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℝ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3) * hr1

set_option maxHeartbeats 1000000 in
theorem rule7_nondegenerate_complex : rule7_nondegenerate.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule7_nondegenerate.conditions rule7_nondegenerate.body
    rule7_nondegenerate.result rule7_nondegenerate.integrals
  intro env hc t hF
  have hr0 : (env "b" * env "c") + (env "a" * env "d") - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval] at h
    linear_combination h
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rule7_nondegenerate])
    simp [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)) (by simp [rule7_nondegenerate])
  have hn4_1 : env "b" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "c" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_3 : env "f" ≠ 0 :=
      by intro h0; simp [Cond.Holds, Defined, eval, h0] at hc4
  have hn4_4 : (2 * env "m") + 1 ≠ 0 := by
    have h := hc4
    simp [Cond.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn4_1 (by linear_combination (1) * hzb)
  have hdd : env "d" ≠ 0 := by
    intro hzd
    have hmono : env "b"*env "c" = 0 := by linear_combination (1) * hr0 - (env "a") * hzd
    simp [hn4_1, hn4_2] at hmono
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule7_nondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule7_nondegenerate, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkk, emm1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule7_nondegenerate, Defined, eval, recEnv, Interp.complex, hkm, emk1,
        Toolkit.intValue_complex_neg_one] at h hn4_1 hn4_2 hn4_3 hn4_4 hda hdd ⊢
    tauto
  · simp only [rule7_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((((env "A" *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (((2 * env "m") + env "n") + 2)))) +
        (((((-1) * env "B") * env "c") * env "d") * ((env "m" + ((-1) * env "n")) + (-1)))) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * env "m") + (((-1) * (env "d") ^ 2) * (env "n" + 1))))) +
        ((env "d" *
        ((((env "A" * env "c") + (env "B" * env "d")) * ((env "m" + env "n") + 2)) +
        ((((-1) * env "c") * env "C") * ((3 * env "m") + ((-1) * env "n"))))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkk, emm1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule7_nondegenerate.integrals.map (·.1)) Φ
        "x" w) rule7_nondegenerate.result) =
            fun w => (((((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
            (env "a" * env "C")) * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            (((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹) +
            ((-1) * (((((2 * env "b") * env "c") * env "d") * ((2 * env "m") + 1)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule7_nondegenerate, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule7_nondegenerate.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule7_nondegenerate, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((env "a" * env "A") + (((-1) * env "b") * env "B")) +
        (env "a" *
        env "C")))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((((2 * env "b") * env "c") * env "f") * ((2 * env "m") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn4_4c : (2 * ((m : ℤ) : ℂ)) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn4_4
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "d"^2 - env "B"*env "b"^2*env "d"^2 +
            env "C"*env "a"*env "b"*env "d"^2) * hP +
            (-env "A"*env "a"*env "c" - 2*env "A"*env "a"*env "d"*S - env "A"*env "b"*env "c"*S -
            2*env "A"*env "b"*env "d"*S^2 - env "A"*env "b"*env "d" - env "B"*env "a"*env "d" -
            2*env "B"*env "b"*env "d"*S - env "C"*env "a"*env "d"*S -
            2*env "C"*env "b"*env "d"*S^2) * hr0 +
            (env "A"*env "c"*env "d" + 2*env "A"*env "d"^2*S + env "B"*env "d"^2 +
            env "C"*env "d"^2*S) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        refine mul_left_cancel₀ hn4_1 ?_
        linear_combination (env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^3*Pk*S -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "d"^2*Pk -
            env "B"*env "b"^2*env "d"^3*Pk*S*((k : ℤ) : ℂ) - env "B"*env "b"^2*env "d"^3*Pk*S +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*Pk +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^3*Pk*S) * hP +
            (-env "A"*env "a"*env "c"^2*Pk - env "A"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℂ) -
            3*env "A"*env "a"*env "c"*env "d"*Pk*S -
            env "A"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℂ) - 2*env "A"*env "a"*env "d"^2*Pk*S^2 -
            env "A"*env "b"*env "c"^2*Pk*S - env "A"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℂ) -
            3*env "A"*env "b"*env "c"*env "d"*Pk*S^2 - env "A"*env "b"*env "c"*env "d"*Pk -
            env "A"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℂ) - 2*env "A"*env "b"*env "d"^2*Pk*S^3 -
            env "A"*env "b"*env "d"^2*Pk*S - env "B"*env "a"*env "c"*env "d"*Pk*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "c"*env "d"*Pk - env "B"*env "a"*env "d"^2*Pk*S*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "d"^2*Pk*S - env "B"*env "b"*env "c"*env "d"*Pk*S*((k : ℤ) : ℂ) -
            2*env "B"*env "b"*env "c"*env "d"*Pk*S -
            env "B"*env "b"*env "d"^2*Pk*S^2*((k : ℤ) : ℂ) - 2*env "B"*env "b"*env "d"^2*Pk*S^2 -
            env "C"*env "a"*env "c"*env "d"*Pk*S*((k : ℤ) : ℂ) -
            env "C"*env "a"*env "c"*env "d"*Pk*S - env "C"*env "a"*env "d"^2*Pk*S^2*((k : ℤ) : ℂ) -
            env "C"*env "a"*env "d"^2*Pk*S^2 -
            env "C"*env "b"*env "c"*env "d"*Pk*S^2*((k : ℤ) : ℂ) -
            2*env "C"*env "b"*env "c"*env "d"*Pk*S^2 -
            env "C"*env "b"*env "d"^2*Pk*S^3*((k : ℤ) : ℂ) - 2*env "C"*env "b"*env "d"^2*Pk*S^3) *
            hr0 + (env "A"*env "c"^2*env "d"*Pk + env "A"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℂ) +
            3*env "A"*env "c"*env "d"^2*Pk*S + env "A"*env "d"^3*Pk*S^2*((k : ℤ) : ℂ) +
            2*env "A"*env "d"^3*Pk*S^2 + env "B"*env "c"*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "B"*env "c"*env "d"^2*Pk + env "B"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "B"*env "d"^3*Pk*S + env "C"*env "c"*env "d"^2*Pk*S*((k : ℤ) : ℂ) +
            env "C"*env "c"*env "d"^2*Pk*S + env "C"*env "d"^3*Pk*S^2*((k : ℤ) : ℂ) +
            env "C"*env "d"^3*Pk*S^2) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        rw [div_eq_iff hden]
        linear_combination (env "A"*env "a"^2*env "d"^2*Pm +
            env "A"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^2*Pm*S - env "B"*env "a"*env "b"*env "d"^2*Pm -
            env "B"*env "b"^2*env "c"*env "d"*Pm*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"^2*Pm*S*((m : ℤ) : ℂ) - env "B"*env "b"^2*env "d"^2*Pm*S +
            env "C"*env "a"^2*env "d"^2*Pm +
            env "C"*env "a"*env "b"*env "c"*env "d"*Pm*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^2*Pm*S) * hP +
            (-2*env "A"*env "a"*env "c"*Pm*S*((m : ℤ) : ℂ) - 2*env "A"*env "a"*env "c"*Pm*S -
            2*env "A"*env "a"*env "d"*Pm*S^2*((m : ℤ) : ℂ) - 4*env "A"*env "a"*env "d"*Pm*S^2 -
            2*env "A"*env "a"*env "d"*Pm*((m : ℤ) : ℂ) - env "A"*env "a"*env "d"*Pm -
            env "A"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℂ) - env "A"*env "b"*env "c"*Pm*S^2 -
            env "A"*env "b"*env "c"*Pm*((m : ℤ) : ℂ) - env "A"*env "b"*env "c"*Pm -
            env "A"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℂ) - 2*env "A"*env "b"*env "d"*Pm*S^3 -
            3*env "A"*env "b"*env "d"*Pm*S*((m : ℤ) : ℂ) - 3*env "A"*env "b"*env "d"*Pm*S -
            2*env "B"*env "a"*env "d"*Pm*S*((m : ℤ) : ℂ) - 3*env "B"*env "a"*env "d"*Pm*S -
            2*env "B"*env "b"*env "d"*Pm*S^2*((m : ℤ) : ℂ) - 2*env "B"*env "b"*env "d"*Pm*S^2 -
            env "B"*env "b"*env "d"*Pm + 2*env "C"*env "a"*env "c"*Pm*S*((m : ℤ) : ℂ) -
            3*env "C"*env "a"*env "d"*Pm*S^2 + env "C"*env "b"*env "c"*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "b"*env "c"*Pm*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "d"*Pm*S^3*((m : ℤ) : ℂ) - 2*env "C"*env "b"*env "d"*Pm*S^3 +
            env "C"*env "b"*env "d"*Pm*S*((m : ℤ) : ℂ) - env "C"*env "b"*env "d"*Pm*S) * hr0 +
            (-env "A"*env "c"^2*Pm*((m : ℤ) : ℂ) - env "A"*env "c"^2*Pm +
            env "A"*env "c"*env "d"*Pm*S*((m : ℤ) : ℂ) - env "A"*env "c"*env "d"*Pm*S +
            2*env "A"*env "d"^2*Pm*S^2*((m : ℤ) : ℂ) + 2*env "A"*env "d"^2*Pm*S^2 +
            env "B"*env "c"*env "d"*Pm*((m : ℤ) : ℂ) - env "B"*env "c"*env "d"*Pm +
            env "B"*env "d"^2*Pm*S*((m : ℤ) : ℂ) + env "B"*env "d"^2*Pm*S +
            env "C"*env "c"^2*Pm*((m : ℤ) : ℂ) + env "C"*env "c"*env "d"*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "c"*env "d"*Pm*S + env "C"*env "d"^2*Pm*S^2) * hr1
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        have hdn0 : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := fun h0 => hn4_4c (by linear_combination (1) * h0)
        field_simp
        linear_combination (env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "A"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            env "A"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "A"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2 -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            env "B"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            2*env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "c"*env "d"^2*env "f"*Pk*Pm*S -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            env "B"*env "b"^2*env "d"^3*env "f"*Pk*Pm*S^2 +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "C"*env "a"^2*env "c"*env "d"^2*env "f"*Pk*Pm +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            env "C"*env "a"^2*env "d"^3*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "c"*env "d"^2*env "f"*Pk*Pm*S +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "a"*env "b"*env "d"^3*env "f"*Pk*Pm*S^2) * hP +
            (-2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            2*env "A"*env "a"*env "c"^2*env "f"*Pk*Pm*S -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            4*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            6*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "A"*env "a"*env "c"*env "d"*env "f"*Pk*Pm -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) -
            4*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 -
            2*env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "A"*env "a"*env "d"^2*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2 -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "A"*env "b"*env "c"^2*env "f"*Pk*Pm -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) -
            3*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            4*env "A"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℂ) -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℂ) -
            2*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            3*env "A"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2 -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            2*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            3*env "B"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            2*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            3*env "B"*env "a"*env "d"^2*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            2*env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) -
            env "B"*env "b"*env "c"*env "d"*env "f"*Pk*Pm -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) -
            2*env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S^3 -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            env "B"*env "b"*env "d"^2*env "f"*Pk*Pm*S +
            2*env "C"*env "a"*env "c"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            2*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            3*env "C"*env "a"*env "c"*env "d"*env "f"*Pk*Pm*S^2 -
            2*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            3*env "C"*env "a"*env "d"^2*env "f"*Pk*Pm*S^3 +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "b"*env "c"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) -
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S^3 -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "c"*env "d"*env "f"*Pk*Pm*S -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((k : ℤ) : ℂ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4*((m : ℤ) : ℂ) -
            2*env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^4 -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) -
            env "C"*env "b"*env "d"^2*env "f"*Pk*Pm*S^2) * hr0 +
            (-env "A"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "A"*env "c"^3*env "f"*Pk*Pm -
            env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            2*env "A"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            3*env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "A"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2 +
            env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3*((m : ℤ) : ℂ) +
            2*env "A"*env "d"^3*env "f"*Pk*Pm*S^3 -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "B"*env "c"^2*env "d"*env "f"*Pk*Pm +
            2*env "B"*env "c"*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "B"*env "d"^3*env "f"*Pk*Pm*S^2 + env "C"*env "c"^3*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) +
            2*env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "c"^2*env "d"*env "f"*Pk*Pm*S +
            env "C"*env "c"*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3*((k : ℤ) : ℂ) +
            env "C"*env "d"^3*env "f"*Pk*Pm*S^3) * hr1

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.S4_1_3_1.rule21_listRule21
  _root_.OSR.Rubi.S4_1_3_1.rule37_listRule37
  _root_.OSR.Rubi.S4_1_3_1.rule9
  _root_.OSR.Rubi.S4_1_4_1.rule7
  _root_.OSR.Rubi.S4_1_4_2.rule13
  _root_.OSR.Rubi.S4_1_4_2.rule35
  _root_.OSR.Rubi.S4_1_4_2.rule4
  _root_.OSR.Rubi.S4_1_3_1.rule6_listRule6
  _root_.OSR.Rubi.S4_1_4_1.rule1
  _root_.OSR.Rubi.S4_1_4_1.rule10
  _root_.OSR.Rubi.S4_1_4_1.rule13
  _root_.OSR.Rubi.S4_1_4_1.rule6
  _root_.OSR.Rubi.S4_1_4_2.rule20
  _root_.OSR.Rubi.S4_1_4_2.rule3_listRule3
  _root_.OSR.Rubi.S4_1_3_1.rule24
  _root_.OSR.Rubi.S4_1_3_1.rule5
  _root_.OSR.Rubi.S4_1_4_1.rule11
  _root_.OSR.Rubi.S4_1_4_1.rule12
  _root_.OSR.Rubi.S4_1_4_1.rule2
  _root_.OSR.Rubi.S4_1_4_2.rule1
  _root_.OSR.Rubi.S4_1_4_2.rule14
  _root_.OSR.Rubi.S4_1_4_2.rule19
  _root_.OSR.Rubi.S4_1_4_2.rule2
  _root_.OSR.Rubi.S4_1_4_2.rule36
  _root_.OSR.Rubi.S4_1_3_1.rule34
  _root_.OSR.Rubi.S4_1_3_1.rule23_listRule23
  _root_.OSR.Rubi.S4_1_4_1.rule3
  _root_.OSR.Rubi.S4_1_4_1.rule15
  _root_.OSR.Rubi.S4_1_4_2.rule17
  _root_.OSR.Rubi.S4_1_4_2.rule18
  _root_.OSR.Rubi.S4_1_4_2.rule6
  _root_.OSR.Rubi.S4_1_4_1.rule14
  _root_.OSR.Rubi.S4_1_4_1.rule5
  _root_.OSR.Rubi.S4_1_4_2.rule11
  _root_.OSR.Rubi.S4_1_4_2.rule12
  _root_.OSR.Rubi.S4_1_4_2.rule5
  _root_.OSR.Rubi.S4_1_3_1.rule18
  _root_.OSR.Rubi.S4_1_3_1.rule19
  _root_.OSR.Rubi.S4_1_4_2.rule15
  _root_.OSR.Rubi.S4_1_4_2.rule16
  _root_.OSR.Rubi.S4_1_4_2.rule7_listRule7
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.4.2 #1: raising `m` by 1. -/
theorem rubi4142r1Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule1_nondegenerate.conditions
      rule1_nondegenerate.body
      rule1_nondegenerate.result rule1_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule1_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rule1_nondegenerate_fractional_real : rule1_nondegenerate.HoldsF .real :=
  rubi4142r1Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule1_nondegenerate_fractional_complex : rule1_nondegenerate.HoldsF .complex :=
  rubi4142r1Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #2: raising `m` by 1. -/
theorem rubi4142r2Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule2_nondegenerate.conditions
      rule2_nondegenerate.body
      rule2_nondegenerate.result rule2_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule2_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hn2 hg1 hb10 hb20
  grind

theorem rule2_nondegenerate_fractional_real : rule2_nondegenerate.HoldsF .real :=
  rubi4142r2Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule2_nondegenerate_fractional_complex : rule2_nondegenerate.HoldsF .complex :=
  rubi4142r2Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #3: raising `m` by 1. -/
theorem rubi4142r3Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule3_nondegenerate.conditions
      rule3_nondegenerate.body
      rule3_nondegenerate.result rule3_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule3_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rule3_nondegenerate_fractional_real : rule3_nondegenerate.HoldsF .real :=
  rubi4142r3Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule3_nondegenerate_fractional_complex : rule3_nondegenerate.HoldsF .complex :=
  rubi4142r3Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #4: raising `m` by 1. -/
theorem rubi4142r4Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule4_nondegenerate.conditions
      rule4_nondegenerate.body
      rule4_nondegenerate.result rule4_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule4_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10
  grind

theorem rule4_nondegenerate_fractional_real : rule4_nondegenerate.HoldsF .real :=
  rubi4142r4Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule4_nondegenerate_fractional_complex : rule4_nondegenerate.HoldsF .complex :=
  rubi4142r4Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #5: rewriting as another integral. -/
theorem rubi4142r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body
      rule5.result rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn4, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul hs).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn3 hn4 hn5 hb10
  grind

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi4142r5_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi4142r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

theorem rule5_real : rule5.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule5.conditions rule5.body
    rule5.result rule5.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rule5])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule5])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rule5])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule5.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule5, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5, Defined, eval, recEnv, Interp.real, em1,
        Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        ((env "b" *
        (((env "B" * env "c") * (env "m" + 3)) +
        (env "d" * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        ((((-1) * env "b") * ((env "c" * env "C") + (env "B" * env "d"))) * (env "m" + 3)))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule5.integrals.map (·.1)) Φ
        "x" w) rule5.result) =
            fun w => (((((((-1) * env "C") * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            Real.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule5, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule5.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule5, eval, Interp.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℝ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

theorem rule5_complex : rule5.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule5.conditions rule5.body
    rule5.result rule5.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rule5])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule5])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rule5])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule5, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule5.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule5, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule5, Defined, eval, recEnv, Interp.complex, em1,
        Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule5, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        ((env "b" *
        (((env "B" * env "c") * (env "m" + 3)) +
        (env "d" * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        ((((-1) * env "b") * ((env "c" * env "C") + (env "B" * env "d"))) * (env "m" + 3)))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule5.integrals.map (·.1)) Φ
        "x" w) rule5.result) =
            fun w => (((((((-1) * env "C") * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            Complex.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule5, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule5.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule5, eval, Interp.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 3 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
        by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℂ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℂ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

/-- 4.1.4.2 #6: rewriting as another integral. -/
theorem rubi4142r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body
      rule6.result rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn4, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul hs).mul (K.hasDerivAt_comp'
    (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 3 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn3 hn4 hn5 hb10
  grind

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi4142r6_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi4142r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

theorem rule6_real : rule6.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule6.conditions rule6.body
    rule6.result rule6.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rule6])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule6])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rule6])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule6.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule6, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6, Defined, eval, recEnv, Interp.real, em1,
        Toolkit.intValue_real_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        (((env "b" * env "d") * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))) *
        Real.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        (((((-1) * env "b") * env "c") * env "C") * (env "m" + 3)))) *
        (Real.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule6.integrals.map (·.1)) Φ
        "x" w) rule6.result) =
            fun w => (((((((-1) * env "C") * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            Real.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule6, eval, recEnv, Interp.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule6.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule6, eval, Interp.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 3 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 := by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m - 1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℝ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℝ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

theorem rule6_complex : rule6.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule6.conditions rule6.body
    rule6.result rule6.integrals
  intro env hc t hF
  have hn3_0 : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rule6])
  have hn3_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule6])
  have hn3_2 : env "m" + 3 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 3)) (.int 0)) (by simp [rule6])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule6, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have em2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have ho1 : m + 1 < 0 → m < 0 := by omega
  have ho2 : m + 2 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule6.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule6, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule6, Defined, eval, recEnv, Interp.complex, em1,
        Toolkit.intValue_complex_neg_one] at h hn3_0 hn3_1 hn3_2 ⊢
    tauto
  · simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (((((env "a" * env "C") * env "d") + (((env "A" * env "b") * env "c") * (env "m" + 3))) +
        (((env "b" * env "d") * ((env "C" * (env "m" + 2)) + (env "A" * (env "m" + 3)))) *
        Complex.sin ((env "e" + (env "f" * t))))) +
        (((-1) *
        ((((2 * env "a") * env "C") * env "d") +
        (((((-1) * env "b") * env "c") * env "C") * (env "m" + 3)))) *
        (Complex.sin ((env "e" + (env "f" * t)))) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule6.integrals.map (·.1)) Φ
        "x" w) rule6.result) =
            fun w => (((((((-1) * env "C") * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            Complex.sin ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m + 1)) *
            (((env "b" * env "f") * (env "m" + 3)))⁻¹) + (1 * ((env "b" * (env "m" + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rule6, eval, recEnv, Interp.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule6.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) *
        (env "A" + (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule6, eval, Interp.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hB0 := hD t hF.self_of_nhds
    have hdz : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hB0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t ((((-1) * env "C") *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ (hdz (m + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t ((((env "b" * env "f") * (env "m" + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply,

      add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 3 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · subst hm0
      simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
          add_zero,
        zero_add]
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"*env "d" - 2*env "C"*env "b"*env "d"*S) * hP
    · have hdm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
        by
        by_cases hm : m < 0
        · exact Or.inl (hB0 hm)
        · exact Or.inr (by omega)
      have e0 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 1 hdm
        rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
      have e1 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 2 hdm
        rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
      have e2 : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
          ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
        have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
            1) 3 hdm
        rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
      simp only [e0, e1]
      generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = P
      generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
      generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
      field_simp
      linear_combination (-env "C"*env "a"^2*env "d"*env "f"*P -
          env "C"*env "a"*env "b"*env "d"*env "f"*P*S*((m : ℤ) : ℂ) -
          3*env "C"*env "a"*env "b"*env "d"*env "f"*P*S -
          env "C"*env "b"^2*env "d"*env "f"*P*S^2*((m : ℤ) : ℂ) -
          2*env "C"*env "b"^2*env "d"*env "f"*P*S^2) * hP

/-- 4.1.4.2 #7: raising `m` by 1. -/
theorem rubi4142r7Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule7_nondegenerate.conditions
      rule7_nondegenerate.body
      rule7_nondegenerate.result rule7_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule7_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, -, -, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he2)
  · field_simp
    subst hw1 hz1 hz2
    clear hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rule7_nondegenerate_fractional_real : rule7_nondegenerate.HoldsF .real :=
  rubi4142r7Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule7_nondegenerate_fractional_complex : rule7_nondegenerate.HoldsF .complex :=
  rubi4142r7Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #11: rewriting as another integral. -/
theorem rubi4142r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body
      rule11.result rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hk1, hn3, hk2, hn6, hn7, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 2 = w1 at *
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi4142r11_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi4142r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

set_option maxHeartbeats 1000000 in
theorem rule11_real : rule11.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule11.conditions rule11.body rule11.result rule11.integrals
  refine openDerivative _ (explicitPart rule11.result) (rule11.integrals.head!.2)
    (coefficient rule11.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    assumption
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule11.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule11, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [Trig4142.cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    · have hc : env "c" = -env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring
    · have hc : env "c" = env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring

/-- 4.1.4.2 #12: rewriting as another integral. -/
theorem rubi4142r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body
      rule12.result rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hk1, hk2, hn3, hn7, hn6, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : m + n + 2 = w1 at *
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind
  · field_simp
    subst hw1 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
    grind

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi4142r12_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi4142r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

set_option maxHeartbeats 1000000 in
theorem rule12_real : rule12.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule12.conditions rule12.body rule12.result rule12.integrals
  refine openDerivative _ (explicitPart rule12.result) (rule12.integrals.head!.2)
    (coefficient rule12.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc4
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    assumption
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule12.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule12, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [Trig4142.cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    · have hc : env "c" = -env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring
    · have hc : env "c" = env "d" := by
        apply mul_left_cancel₀ hb
        rw [ha] at hc0
        linarith only [hc0]
      rw [ha,hc]
      ring

/-- 4.1.4.2 #13: raising `m` by 1. -/
theorem rubi4142r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body
      rule13_nondegenerate.result rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  rubi4142r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
  rubi4142r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #14: raising `m` by 1. -/
theorem rubi4142r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body
      rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, ⟨hn3, hn4⟩, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : 2 * m + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  rubi4142r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  rubi4142r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #15: raising `n` by 1. -/
theorem rubi4142r15_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule15.conditions
      rule15.body
      rule15.result rule15.integrals := by
  intro env hcs t hF
  simp [rule15, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn6, hn5, hn3, hn4, he1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rule15_fractional_real : rule15.HoldsF .real :=
  rubi4142r15_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule15_fractional_complex : rule15.HoldsF .complex :=
  rubi4142r15_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

set_option maxHeartbeats 1000000 in
theorem rule15_real : rule15.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule15.conditions rule15.body
    rule15.result rule15.integrals
  intro env hc t hF
  have hr1 : ((env "m"*((((env "c"^2)*env "C")+(((-1*env "B")*env "c")*env "d"))+(env "A"*(env "d"^2))))*((env "a"^2)+(-1*(env "b"^2)))) = 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.eq (.app2 .mul (.app2 .mul (.var "m") (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule15])
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule15])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule15])
  have hn5_0 : env "d" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "d") (.int 0)) (by simp [rule15])
  have hn5_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule15])
  have hn5_2 : env "n" + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 1)) (.int 0)) (by simp [rule15])
  have hdb : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real] using hc (.ne (.var "b") (.int 0)) (by simp [rule15])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule15.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule15, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, emk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule15, Defined, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2 hn5_0 hn5_1 hn5_2 hdb ⊢
    tauto
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1)) *
        ((((env "A" * env "d") *
        (((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "n" + 1)))) +
        (((env "c" * env "C") + (((-1) * env "B") * env "d")) *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + 1))))) +
        ((env "b" *
        (((env "d" * ((env "B" * env "c") + (((-1) * env "A") * env "d"))) *
        ((env "m" + env "n") + 2)) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (env "n" + 1)))))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, emk1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule15.integrals.map (·.1)) Φ
        "x" w) rule15.result) =
            fun w => ((((((-1) *
            ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
            (env "A" * (env "d") ^ 2))) * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            ((((env "d" * env "f") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            (1 * ((((env "b" * env "d") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule15, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule15.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Real.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule15, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
        (env "A" *
        (env "d") ^ 2))))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "d" * env "f") * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn5_2c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn5_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "d"^3 + env "B"*env "c"*env "d"^2 -
            env "C"*env "c"^2*env "d") * hP + (0) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "c"*env "d"^3*Pk*((k : ℤ) : ℝ) -
            env "A"*env "c"*env "d"^3*Pk - env "A"*env "d"^4*Pk*S*((k : ℤ) : ℝ) -
            env "A"*env "d"^4*Pk*S + env "B"*env "c"^2*env "d"^2*Pk*((k : ℤ) : ℝ) +
            env "B"*env "c"^2*env "d"^2*Pk + env "B"*env "c"*env "d"^3*Pk*S*((k : ℤ) : ℝ) +
            env "B"*env "c"*env "d"^3*Pk*S - env "C"*env "c"^3*env "d"*Pk*((k : ℤ) : ℝ) -
            env "C"*env "c"^3*env "d"*Pk - env "C"*env "c"^2*env "d"^2*Pk*S*((k : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"^2*Pk*S) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "d"^3*Pm -
            env "A"*env "b"^2*env "c"*env "d"^2*Pm*((m : ℤ) : ℝ) -
            env "A"*env "b"^2*env "d"^3*Pm*S*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^3*Pm*S +
            env "B"*env "a"*env "b"*env "c"*env "d"^2*Pm +
            env "B"*env "b"^2*env "c"^2*env "d"*Pm*((m : ℤ) : ℝ) +
            env "B"*env "b"^2*env "c"*env "d"^2*Pm*S*((m : ℤ) : ℝ) +
            env "B"*env "b"^2*env "c"*env "d"^2*Pm*S -
            env "C"*env "a"*env "b"*env "c"^2*env "d"*Pm -
            env "C"*env "b"^2*env "c"^3*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S) * hP +
            (Pm*S*env "d" + Pm*env "c") * hr1
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*((k : ℤ) : ℝ) - env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - 2*env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2 + env "B"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) + env "B"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm + env "B"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) + env "B"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) + env "B"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) + 2*env "B"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) + env "B"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) + env "B"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) + env "B"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S^2 - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^4*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - 2*env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2) * hP + (Pk*Pm*S^2*env "d"^2*env "f" + 2*Pk*Pm*S*env "c"*env "d"*env "f" + Pk*Pm*env "c"^2*env "f") * hr1

set_option maxHeartbeats 1000000 in
theorem rule15_complex : rule15.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule15.conditions rule15.body
    rule15.result rule15.integrals
  intro env hc t hF
  have hr1 : ((env "m"*((((env "c"^2)*env "C")+(((-1*env "B")*env "c")*env "d"))+(env "A"*(env "d"^2))))*((env "a"^2)+(-1*(env "b"^2)))) = 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.eq (.app2 .mul (.app2 .mul (.var "m") (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule15])
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule15])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule15])
  have hn5_0 : env "d" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "d") (.int 0)) (by simp [rule15])
  have hn5_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule15])
  have hn5_2 : env "n" + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 1)) (.int 0)) (by simp [rule15])
  have hdb : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex] using hc (.ne (.var "b") (.int 0)) (by simp [rule15])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule15, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule15.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule15, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm, emk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule15, Defined, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2 hn5_0 hn5_1 hn5_2 hdb ⊢
    tauto
  · simp only [rule15, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1)) *
        ((((env "A" * env "d") *
        (((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "n" + 1)))) +
        (((env "c" * env "C") + (((-1) * env "B") * env "d")) *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + 1))))) +
        ((env "b" *
        (((env "d" * ((env "B" * env "c") + (((-1) * env "A") * env "d"))) *
        ((env "m" + env "n") + 2)) +
        (((-1) * env "C") *
        (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (env "n" + 1)))))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, emk1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule15.integrals.map (·.1)) Φ
        "x" w) rule15.result) =
            fun w => ((((((-1) *
            ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
            (env "A" * (env "d") ^ 2))) * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            ((((env "d" * env "f") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            (1 * ((((env "b" * env "d") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule15, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule15.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        ((env "A" + (env "B" * Complex.sin ((env "e" + (env "f" * t))))) +
        (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule15, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        ((((env "c") ^ 2 * env "C") + ((((-1) * env "B") * env "c") * env "d")) +
        (env "A" *
        (env "d") ^ 2))))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "d" * env "f") * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn5_2c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn5_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "d"^3 + env "B"*env "c"*env "d"^2 -
            env "C"*env "c"^2*env "d") * hP + (0) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "c"*env "d"^3*Pk*((k : ℤ) : ℂ) -
            env "A"*env "c"*env "d"^3*Pk - env "A"*env "d"^4*Pk*S*((k : ℤ) : ℂ) -
            env "A"*env "d"^4*Pk*S + env "B"*env "c"^2*env "d"^2*Pk*((k : ℤ) : ℂ) +
            env "B"*env "c"^2*env "d"^2*Pk + env "B"*env "c"*env "d"^3*Pk*S*((k : ℤ) : ℂ) +
            env "B"*env "c"*env "d"^3*Pk*S - env "C"*env "c"^3*env "d"*Pk*((k : ℤ) : ℂ) -
            env "C"*env "c"^3*env "d"*Pk - env "C"*env "c"^2*env "d"^2*Pk*S*((k : ℤ) : ℂ) -
            env "C"*env "c"^2*env "d"^2*Pk*S) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "d"^3*Pm -
            env "A"*env "b"^2*env "c"*env "d"^2*Pm*((m : ℤ) : ℂ) -
            env "A"*env "b"^2*env "d"^3*Pm*S*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^3*Pm*S +
            env "B"*env "a"*env "b"*env "c"*env "d"^2*Pm +
            env "B"*env "b"^2*env "c"^2*env "d"*Pm*((m : ℤ) : ℂ) +
            env "B"*env "b"^2*env "c"*env "d"^2*Pm*S*((m : ℤ) : ℂ) +
            env "B"*env "b"^2*env "c"*env "d"^2*Pm*S -
            env "C"*env "a"*env "b"*env "c"^2*env "d"*Pm -
            env "C"*env "b"^2*env "c"^3*Pm*((m : ℤ) : ℂ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S) * hP +
            (Pm*S*env "d" + Pm*env "c") * hr1
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*((k : ℤ) : ℂ) - env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - 2*env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2 + env "B"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) + env "B"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm + env "B"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) + env "B"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) + env "B"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) + 2*env "B"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) + env "B"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S + env "B"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) + env "B"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) + env "B"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S^2 - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^4*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - 2*env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2) * hP + (Pk*Pm*S^2*env "d"^2*env "f" + 2*Pk*Pm*S*env "c"*env "d"*env "f" + Pk*Pm*env "c"^2*env "f") * hr1

/-- 4.1.4.2 #16: raising `n` by 1. -/
theorem rubi4142r16_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule16.conditions
      rule16.body
      rule16.result rule16.integrals := by
  intro env hcs t hF
  simp [rule16, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hk1, hk2, hn4, hn6, hn3, hn5, hk3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rule16_fractional_real : rule16.HoldsF .real :=
  rubi4142r16_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule16_fractional_complex : rule16.HoldsF .complex :=
  rubi4142r16_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

set_option maxHeartbeats 1000000 in
theorem rule16_real : rule16.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule16.conditions rule16.body
    rule16.result rule16.integrals
  intro env hc t hF
  have hr1 : ((env "m"*env "A")*((env "a"^2)+(-1*(env "b"^2)))) = 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.eq (.app2 .mul (.app2 .mul (.var "m") (.var "A")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule16])
  have hr1b : ((env "m"*env "c")*((env "a"^2)+(-1*(env "b"^2)))) = 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.eq (.app2 .mul (.app2 .mul (.var "m") (.var "c")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule16])
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule16])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule16])
  have hn5_0 : env "d" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "d") (.int 0)) (by simp [rule16])
  have hn5_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule16])
  have hn5_2 : env "n" + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 1)) (.int 0)) (by simp [rule16])
  have hdb : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.real] using hc (.ne (.var "b") (.int 0)) (by simp [rule16])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16, Defined, eval, Interp.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.real (Function.update env "x" w) rule16.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule16, Defined, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.real, hkm, emk1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule16, Defined, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn2 hn5_0 hn5_1 hn5_2 hdb ⊢
    tauto
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1)) *
        ((((env "A" * env "d") *
        (((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "n" + 1)))) +
        ((env "c" * env "C") *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + 1))))) +
        ((((-1) * env "b") *
        (((env "A" * (env "d") ^ 2) * ((env "m" + env "n") + 2)) +
        (env "C" * (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (env "n" + 1)))))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.real, hkm, emk1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.real (recEnv env (rule16.integrals.map (·.1)) Φ
        "x" w) rule16.result) =
            fun w => ((((((-1) * (((env "c") ^ 2 * env "C") + (env "A" * (env "d") ^ 2))) *
            Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            ((((env "d" * env "f") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            (1 * ((((env "b" * env "d") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule16, eval, recEnv, Interp.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.real (Function.update env "x" t) rule16.body =
        (((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        (env "A" + (env "C" * (Real.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule16, eval, Interp.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        (((env "c") ^ 2 * env "C") +
        (env "A" *
        (env "d") ^ 2))))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "d" * env "f") * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn5_2c : ((k : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn5_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "d"^3 - env "C"*env "c"^2*env "d") * hP + (0) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "c"*env "d"^3*Pk*((k : ℤ) : ℝ) -
            env "A"*env "c"*env "d"^3*Pk - env "A"*env "d"^4*Pk*S*((k : ℤ) : ℝ) -
            env "A"*env "d"^4*Pk*S - env "C"*env "c"^3*env "d"*Pk*((k : ℤ) : ℝ) -
            env "C"*env "c"^3*env "d"*Pk - env "C"*env "c"^2*env "d"^2*Pk*S*((k : ℤ) : ℝ) -
            env "C"*env "c"^2*env "d"^2*Pk*S) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
            by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "d"^3*Pm -
            env "A"*env "b"^2*env "c"*env "d"^2*Pm*((m : ℤ) : ℝ) -
            env "A"*env "b"^2*env "d"^3*Pm*S*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^3*Pm*S -
            env "C"*env "a"*env "b"*env "c"^2*env "d"*Pm -
            env "C"*env "b"^2*env "c"^3*Pm*((m : ℤ) : ℝ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S*((m : ℤ) : ℝ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S) * hP +
            (Pm*S*env "d"^3 + Pm*env "c"*env "d"^2) * hr1 +
          (Pm*S*env "C"*env "c"*env "d" + Pm*env "C"*env "c"^2) * hr1b
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 1 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*((k : ℤ) : ℝ) - env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - 2*env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2 - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℝ) - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^4*env "f"*Pk*Pm*((m : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) - 2*env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℝ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2) * hP + (Pk*Pm*S^2*env "d"^4*env "f" + 2*Pk*Pm*S*env "c"*env "d"^3*env "f" + Pk*Pm*env "c"^2*env "d"^2*env "f") * hr1 +
          (Pk*Pm*S^2*env "C"*env "c"*env "d"^2*env "f" + 2*Pk*Pm*S*env "C"*env "c"^2*env "d"*env "f" + Pk*Pm*env "C"*env "c"^3*env "f") * hr1b

set_option maxHeartbeats 1000000 in
theorem rule16_complex : rule16.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule16.conditions rule16.body
    rule16.result rule16.integrals
  intro env hc t hF
  have hr1 : ((env "m"*env "A")*((env "a"^2)+(-1*(env "b"^2)))) = 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.eq (.app2 .mul (.app2 .mul (.var "m") (.var "A")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule16])
  have hr1b : ((env "m"*env "c")*((env "a"^2)+(-1*(env "b"^2)))) = 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.eq (.app2 .mul (.app2 .mul (.var "m") (.var "c")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)) (by simp [rule16])
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule16])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rule16])
  have hn5_0 : env "d" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "d") (.int 0)) (by simp [rule16])
  have hn5_1 : env "f" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rule16])
  have hn5_2 : env "n" + 1 ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "n") (.int 1)) (.int 0)) (by simp [rule16])
  have hdb : env "b" ≠ 0 := by
    simpa [Cond.Holds, Defined, eval, Interp.complex] using hc (.ne (.var "b") (.int 0)) (by simp [rule16])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16, Defined, eval, Interp.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rule16, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq _ _).2 (by rw [(intValue?_eq _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined Interp.complex (Function.update env "x" w) rule16.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rule16, Defined, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, Interp.complex, hkm, emk1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rule16, Defined, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn2 hn5_0 hn5_1 hn5_2 hdb ⊢
    tauto
  · simp only [rule16, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1)) *
        ((((env "A" * env "d") *
        (((env "a" * env "d") * env "m") + ((env "b" * env "c") * (env "n" + 1)))) +
        ((env "c" * env "C") *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + 1))))) +
        ((((-1) * env "b") *
        (((env "A" * (env "d") ^ 2) * ((env "m" + env "n") + 2)) +
        (env "C" * (((env "c") ^ 2 * (env "m" + 1)) + ((env "d") ^ 2 * (env "n" + 1)))))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, Interp.complex, hkm, emk1, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval Interp.complex (recEnv env (rule16.integrals.map (·.1)) Φ
        "x" w) rule16.result) =
            fun w => ((((((-1) * (((env "c") ^ 2 * env "C") + (env "A" * (env "d") ^ 2))) *
            Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k + 1)) *
            ((((env "d" * env "f") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) +
            (1 * ((((env "b" * env "d") * (env "n" + 1)) *
            ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹) * Φ "I1" w := by
      funext w
      simp [rule16, eval, recEnv, Interp.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval Interp.complex (Function.update env "x" t) rule16.body =
        (((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k)) *
        (env "A" + (env "C" * (Complex.sin ((env "e" + (env "f" * t)))) ^ 2)) := by
      simp [rule16, eval, Interp.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        (((env "c") ^ 2 * env "C") +
        (env "A" *
        (env "d") ^ 2))))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((((env "d" * env "f") * (env "n" + 1)) * ((env "c") ^ 2 + ((-1) * (env "d") ^ 2))))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, add_sub_cancel_right]
    have hn5_2c : ((k : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq _ _).1 hkk]; exact hn5_2
    rw [(intValue?_eq _ _).1 hkm] at *
    rw [(intValue?_eq _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        subst hk0
        simp only [zero_add, zero_sub, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "d"^3 - env "C"*env "c"^2*env "d") * hP + (0) * hr1
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "c"*env "d"^3*Pk*((k : ℤ) : ℂ) -
            env "A"*env "c"*env "d"^3*Pk - env "A"*env "d"^4*Pk*S*((k : ℤ) : ℂ) -
            env "A"*env "d"^4*Pk*S - env "C"*env "c"^3*env "d"*Pk*((k : ℤ) : ℂ) -
            env "C"*env "c"^3*env "d"*Pk - env "C"*env "c"^2*env "d"^2*Pk*S*((k : ℤ) : ℂ) -
            env "C"*env "c"^2*env "d"^2*Pk*S) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
            1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "d"^3*Pm -
            env "A"*env "b"^2*env "c"*env "d"^2*Pm*((m : ℤ) : ℂ) -
            env "A"*env "b"^2*env "d"^3*Pm*S*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^3*Pm*S -
            env "C"*env "a"*env "b"*env "c"^2*env "d"*Pm -
            env "C"*env "b"^2*env "c"^3*Pm*((m : ℤ) : ℂ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S*((m : ℤ) : ℂ) -
            env "C"*env "b"^2*env "c"^2*env "d"*Pm*S) * hP +
            (Pm*S*env "d"^3 + Pm*env "c"*env "d"^2) * hr1 +
          (Pm*S*env "C"*env "c"*env "d" + Pm*env "C"*env "c"^2) * hr1b
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ k =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := Toolkit.zpow_add_natCast_of ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm*((k : ℤ) : ℂ) - env "A"*env "a"*env "b"*env "c"*env "d"^3*env "f"*Pk*Pm - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - env "A"*env "a"*env "b"*env "d"^4*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - 2*env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "c"*env "d"^3*env "f"*Pk*Pm*S - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "A"*env "b"^2*env "d"^4*env "f"*Pk*Pm*S^2 - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm*((k : ℤ) : ℂ) - env "C"*env "a"*env "b"*env "c"^3*env "d"*env "f"*Pk*Pm - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - env "C"*env "a"*env "b"*env "c"^2*env "d"^2*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^4*env "f"*Pk*Pm*((m : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) - 2*env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^3*env "d"*env "f"*Pk*Pm*S - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((k : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2*((m : ℤ) : ℂ) - env "C"*env "b"^2*env "c"^2*env "d"^2*env "f"*Pk*Pm*S^2) * hP + (Pk*Pm*S^2*env "d"^4*env "f" + 2*Pk*Pm*S*env "c"*env "d"^3*env "f" + Pk*Pm*env "c"^2*env "d"^2*env "f") * hr1 +
          (Pk*Pm*S^2*env "C"*env "c"*env "d"^2*env "f" + 2*Pk*Pm*S*env "C"*env "c"^2*env "d"*env "f" + Pk*Pm*env "C"*env "c"^3*env "f") * hr1b

/-- 4.1.4.2 #17: rewriting as another integral. -/
theorem rubi4142r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body
      rule17.result rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hk1, hn4, hn5, hn6, hk2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n + 2 = w3 at *
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rubi4142r17_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rubi4142r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

set_option maxHeartbeats 1000000 in
theorem rule17_real : rule17.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17.conditions rule17.body rule17.result rule17.integrals
  refine openDerivative _ (explicitPart rule17.result) (rule17.integrals.head!.2)
    (coefficient rule17.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule17.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule17, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [Trig4142.cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

/-- 4.1.4.2 #18: rewriting as another integral. -/
theorem rubi4142r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body
      rule18.result rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hk1, hn5, hn4, hk2, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n + 2 = w3 at *
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hg1 hb10 hb20
    grind

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi4142r18_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi4142r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

set_option maxHeartbeats 1000000 in
theorem rule18_real : rule18.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule18.conditions rule18.body rule18.result rule18.integrals
  refine openDerivative _ (explicitPart rule18.result) (rule18.integrals.head!.2)
    (coefficient rule18.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have ht := hF.self_of_nhds
    trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, hm] at ht
  have em := (intValue?_eq _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have ht := hF.self_of_nhds
    trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, hn] at ht
  have en := (intValue?_eq _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc1
  have hc5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  trigSimp [Cond.Holds, Defined, eval, Interp.real, em, en] at hc5
  have h0 := hF.self_of_nhds
  trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h0
  repeat' casesm* _ ∧ _
  clear hcs
  have hu : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hv : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) ≠ 0 := by assumption
  have hD := Trig4142.primitive hu hv
  have ha : (env "a")^2-(env "b")^2=0 := by linarith only [hc1]
  have hb : env "b" ≠ 0 := by
    intro hb
    have hz : env "a"=0 := by rw [hb] at ha; nlinarith only [ha]
    simp [hb,hz] at hc0
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination ha
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, em, en]
    all_goals (repeat' apply And.intro) <;> trigDomain
  · filter_upwards [hF] with v h
    trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, em, en] at h ⊢
    repeat' casesm* _ ∧ _
    have hu₀ : km<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hv₀ : kn<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := by assumption
    have hu₁ : km+1<0 → (env "a"+env "b"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hu₀ (by omega)
    have hv₁ : kn+1<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*v)) ≠ 0 := fun h => hv₀ (by omega)
    repeat' apply And.intro
    all_goals trigDomain
  · let k : ℝ := -1*(env "C")*((((env "d")*(env "f"))*(((km:ℝ)+(kn:ℝ))+2)))⁻¹
    have hfun : (fun z => eval Interp.real (Function.update env "x" z) (explicitPart rule18.result)) =
        fun z => k * (Real.cos (env "e"+env "f"*z)*(env "a"+env "b"*Real.sin (env "e"+env "f"*z))^km*(env "c"+env "d"*Real.sin (env "e"+env "f"*z))^(kn+1)) := by
      funext z
      trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
      ring
    rw [hfun]
    apply (hD.const_mul k).congr_deriv
    trigSimp [rule18, explicitPart, coefficient, Defined, eval, Interp.real, em, en, k]
    rw [Trig4142.cosineWeight km ha hb]
    generalize (env "a"+env "b"*Real.sin (env "e"+env "f"*t))^km=P
    generalize (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^kn=Q
    generalize Real.sin (env "e"+env "f"*t) = S
    field_simp [*]
    rcases haCases with ha | ha
    all_goals (rw [ha]; ring)

/-- 4.1.4.2 #19: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi4142r19Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule19_nondegenerate.conditions
      rule19_nondegenerate.body
      rule19_nondegenerate.result rule19_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule19_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rule19_nondegenerate_fractional_real : rule19_nondegenerate.HoldsF .real :=
  rubi4142r19Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule19_nondegenerate_fractional_complex : rule19_nondegenerate.HoldsF .complex :=
  rubi4142r19Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

/-- 4.1.4.2 #20: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi4142r20Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body
      rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn3, -, -, ⟨⟨hn4, hn5⟩, hn6⟩, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_interp_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_interp_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp' (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp' (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn1 hn2 hn3 hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi4142r20Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_trig_derivatives

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi4142r20Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_trig_derivatives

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_listRule7_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule7_listRule7.conditions rule7_listRule7.body
        rule7_listRule7.result rule7_listRule7.integrals := by
  refine L.reduction (derivative% rule7_listRule7) rfl (by decide) fun env hc x hF => ?_
  simp only [rule7_listRule7, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H10⟩, ⟨⟨⟨H9, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a - B * b + C * a) * (a * m - a * n - a - b * m * I.sin
      (e + f * x) - b * n * I.sin (e + f * x) - b * I.sin (e + f * x))) / (2 * a * (2 * m + 1) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 + B * a * b * m - B * a * b * n - B *
      a * b - B * b ^ 2 * m * I.sin (e + f * x) - B * b ^ 2 * n * I.sin
      (e + f * x) - B * b ^ 2 * I.sin (e + f * x) - C * a ^ 2 * m + C * a * b * m * I.sin
      (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule7_listRule7_fractional_real : rule7_listRule7.HoldsF .real :=
    rule7_listRule7_reduction Laws.real .real

theorem rule7_listRule7_fractional_complex : rule7_listRule7.HoldsF .complex :=
    rule7_listRule7_reduction Laws.complex .complex

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.reduction (derivative% rule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A + C) * (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x) - b * I.sin (e + f * x))) / (2 * (2 * m + 1) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 - C * a ^ 2 * m + C * a * b * m *
      I.sin (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule8_fractional_real : rule8.HoldsF .real := rule8_reduction Laws.real .real

theorem rule8_fractional_complex : rule8.HoldsF .complex := rule8_reduction Laws.complex .complex

theorem rule8_listRule8_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule8_listRule8.conditions rule8_listRule8.body
        rule8_listRule8.result rule8_listRule8.integrals := by
  refine L.reduction (derivative% rule8_listRule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule8_listRule8, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨hq1, hq2, -, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : 2 * b * (-(a * d) / b) * f * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * f * (2 * m + 1) = (-2) * a * d * f * (2 * m + 1) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H5)) (H3)) (hn1)
  have hn3 : 2 * b * (-(a * d) / b) * d * (2 * m + 1) ≠ 0 := by
    rw [show 2 * b * (-(a * d) / b) * d * (2 * m + 1) = (-2) * a * (2 * m + 1) * d ^ 2 by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A + C) * (a * m - a * n - a - b * m * I.sin (e + f * x) - b * n * I.sin
      (e + f * x) - b * I.sin (e + f * x))) / (2 * (2 * m + 1) * (a + b * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_relation ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) m * (A * a ^ 2 * m + A * a ^ 2 + A * a * b * m * I.sin
      (e + f * x) - A * a * b * n * I.sin (e + f * x) - A * a * b * I.sin
      (e + f * x) - 2 * A * b ^ 2 * m * I.sin (e + f * x) ^ 2 - A * b ^ 2 * n * I.sin
      (e + f * x) ^ 2 - 2 * A * b ^ 2 * I.sin (e + f * x) ^ 2 - C * a ^ 2 * m + C * a * b * m *
      I.sin (e + f * x) - C * a * b * n * I.sin (e + f * x) - C * a * b * I.sin
      (e + f * x) - C * b ^ 2 * n * I.sin (e + f * x) ^ 2 - C * b ^ 2 * I.sin (e + f * x) ^ 2)) /
      (2 * a * (2 * m + 1) * b ^ 2 * (a + b * I.sin (e + f * x)))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule8_listRule8_fractional_real : rule8_listRule8.HoldsF .real :=
    rule8_listRule8_reduction Laws.real .real

theorem rule8_listRule8_fractional_complex : rule8_listRule8.HoldsF .complex :=
    rule8_listRule8_reduction Laws.complex .complex

/-- `rule21` where the denominators of the result are not zero. -/
def rule21_nondegenerate : CRule := {rule21 with
  id := rule21.id ++ "_nondegenerate"
  conditions := rule21.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))
      (.int 0)]}

theorem rule21_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule21_nondegenerate.conditions rule21_nondegenerate.body
        rule21_nondegenerate.result rule21_nondegenerate.integrals := by
  refine L.reduction (derivative% rule21_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21_nondegenerate, rule21, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H12⟩, ⟨⟨⟨H11, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H10)⟩, mul_ne_zero
      (H6) (H10)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule21_nondegenerate_fractional_real : rule21_nondegenerate.HoldsF .real :=
    rule21_nondegenerate_reduction Laws.real

theorem rule21_nondegenerate_fractional_complex : rule21_nondegenerate.HoldsF .complex :=
    rule21_nondegenerate_reduction Laws.complex

/-- `rule22` where the denominators of the result are not zero. -/
def rule22_nondegenerate : CRule := {rule22 with
  id := rule22.id ++ "_nondegenerate"
  conditions := rule22.conditions ++ [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))
      (.int 0)]}

theorem rule22_nondegenerate_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions rule22_nondegenerate.body
        rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  refine L.reduction (derivative% rule22_nondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22_nondegenerate, rule22, List.cons_append, List.nil_append, Conds, CondVal, Doms,
      Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "C" = C at *
  obtain ⟨H1, H2, H3, Hg1, -, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H9)⟩, mul_ne_zero (H6)
      (H9)⟩, ?_⟩
  refine eq_of_relation ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * C * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (d *
      (m + n + 2) * (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
    rule22_nondegenerate_reduction Laws.real

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
    rule22_nondegenerate_reduction Laws.complex

theorem rule25_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25.conditions rule25.body rule25.result rule25.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a,
      env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  replace H9 := H9.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H11 ⊢
  have hn1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  refine ⟨⟨⟨hr1, H10, hn1⟩, ⟨Or.inr hp1.1, H10⟩, H11⟩, ⟨pow_ne_zero _ (H7), pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * X1) + X2 ^ 2) + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule25_fractional_real : rule25.HoldsF .real := rule25_linear Laws.real

theorem rule25_fractional_complex : rule25.HoldsF .complex := rule25_linear Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "e" = e, env "f" = f, env "C" = C, env "a" = a, env "b" = b, env "d" = d at *
  have H6 := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  replace H8 := H8.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have H7 : d ≠ 0 := fun h => L.of_root_ne H9
    (fun h' => H10 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h')) (by rw [h, zero_mul])
  refine ⟨⟨⟨H9, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨Or.inr hp1.1, H9⟩, H10⟩, ⟨mul_ne_zero (H6) (H7), H6⟩, ?_⟩
  have hn2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  have hn3 := L.of_root_ne H9 hn2
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination d * h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : b = (-a + X2 ^ 2) / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  generalize eD1 : a + (-a + X2 ^ 2) / X1 * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_reduction Laws.real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_reduction Laws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule24_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.reduction (derivative% rule24) rfl (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, Smooth, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "d" = d at *
  have H5 := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (Laws.not_int 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.half_pow (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H7
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H9 ⊢
  have H6 : d ≠ 0 := fun h => L.of_root_ne H8
    (fun h' => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h')) (by rw [h, zero_mul])
  refine ⟨⟨⟨H8, hr1, (L.root_ne hr1 (L.pow.ne_zero _ _ H7))⟩, ⟨Or.inr hp1.1, H8⟩, H9⟩, ⟨mul_ne_zero (H5) (H6), H5⟩, ?_⟩
  have hn2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) * h)
  have hn3 := L.of_root_ne H8 hn2
  have hn4 : I.sin (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination d * h)
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : b = (-a + X2 ^ 2) / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  have hd_hs2 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : d = X3 ^ 2 / X1 := (eq_div_iff hd_hs2).2 (by linear_combination -hs2)
  generalize eD1 : a + (-a + X2 ^ 2) / X1 * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_reduction Laws.real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_reduction Laws.complex

end

end OSR.Rubi.S4_1_4_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S4_1_4_2.rule1_complex : OSR.Rubi.S4_1_4_2.rule1.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_4_2.rule1_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule1, OSR.Rubi.S4_1_4_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule1_nondegenerate_complex

theorem OSR.Rubi.S4_1_4_2.rule1_fractional_complex : OSR.Rubi.S4_1_4_2.rule1.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule1_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule1, OSR.Rubi.S4_1_4_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule1_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule1_fractional_real : OSR.Rubi.S4_1_4_2.rule1.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule1_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule1, OSR.Rubi.S4_1_4_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule1_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule1_real : OSR.Rubi.S4_1_4_2.rule1.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule1_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule1, OSR.Rubi.S4_1_4_2.rule1_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h1 := h (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule1])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule1_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule13_fractional_complex : OSR.Rubi.S4_1_4_2.rule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule13, OSR.Rubi.S4_1_4_2.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule13_fractional_real : OSR.Rubi.S4_1_4_2.rule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule13, OSR.Rubi.S4_1_4_2.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule13_real : OSR.Rubi.S4_1_4_2.rule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule13, OSR.Rubi.S4_1_4_2.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule13_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule14_fractional_complex : OSR.Rubi.S4_1_4_2.rule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule14, OSR.Rubi.S4_1_4_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule14_fractional_real : OSR.Rubi.S4_1_4_2.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule14, OSR.Rubi.S4_1_4_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule14_real : OSR.Rubi.S4_1_4_2.rule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule14, OSR.Rubi.S4_1_4_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h2 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h3 := h (.gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h5 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      have h8 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule14_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule19_fractional_complex : OSR.Rubi.S4_1_4_2.rule19.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule19, OSR.Rubi.S4_1_4_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule19_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule19_fractional_real : OSR.Rubi.S4_1_4_2.rule19.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule19, OSR.Rubi.S4_1_4_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule19_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule19_real : OSR.Rubi.S4_1_4_2.rule19.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule19_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule19, OSR.Rubi.S4_1_4_2.rule19_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule19])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule19_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule2_complex : OSR.Rubi.S4_1_4_2.rule2.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_4_2.rule2_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule2, OSR.Rubi.S4_1_4_2.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule2_nondegenerate_complex

theorem OSR.Rubi.S4_1_4_2.rule2_fractional_complex : OSR.Rubi.S4_1_4_2.rule2.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule2_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule2, OSR.Rubi.S4_1_4_2.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule2_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule2_fractional_real : OSR.Rubi.S4_1_4_2.rule2.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule2_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule2, OSR.Rubi.S4_1_4_2.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule2_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule2_real : OSR.Rubi.S4_1_4_2.rule2.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule2_nondegenerate) rfl [(.ne (.pow (.var "b") (.int 2)) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule2, OSR.Rubi.S4_1_4_2.rule2_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule2])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule2_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule20_fractional_complex : OSR.Rubi.S4_1_4_2.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule20, OSR.Rubi.S4_1_4_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule20_fractional_real : OSR.Rubi.S4_1_4_2.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule20, OSR.Rubi.S4_1_4_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule20_real : OSR.Rubi.S4_1_4_2.rule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule20, OSR.Rubi.S4_1_4_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h1 := h (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h2 := h (.gt (.int (-1)) (.var "n")) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule20_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule3_listRule3_complex : OSR.Rubi.S4_1_4_2.rule3_listRule3.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_4_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3, OSR.Rubi.S4_1_4_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule3_nondegenerate_complex

theorem OSR.Rubi.S4_1_4_2.rule3_listRule3_fractional_complex : OSR.Rubi.S4_1_4_2.rule3_listRule3.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3, OSR.Rubi.S4_1_4_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule3_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule3_listRule3_fractional_real : OSR.Rubi.S4_1_4_2.rule3_listRule3.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3, OSR.Rubi.S4_1_4_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule3_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule3_listRule3_real : OSR.Rubi.S4_1_4_2.rule3_listRule3.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule3_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3, OSR.Rubi.S4_1_4_2.rule3_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule3_listRule3])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule3_nondegenerate_real

theorem OSR.Rubi.S4_1_4_2.rule4_complex : OSR.Rubi.S4_1_4_2.rule4.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S4_1_4_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule4, OSR.Rubi.S4_1_4_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule4_nondegenerate_complex

theorem OSR.Rubi.S4_1_4_2.rule4_fractional_complex : OSR.Rubi.S4_1_4_2.rule4.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S4_1_4_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule4, OSR.Rubi.S4_1_4_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S4_1_4_2.rule4_nondegenerate_fractional_complex

theorem OSR.Rubi.S4_1_4_2.rule4_fractional_real : OSR.Rubi.S4_1_4_2.rule4.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S4_1_4_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule4, OSR.Rubi.S4_1_4_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule4_nondegenerate_fractional_real

theorem OSR.Rubi.S4_1_4_2.rule4_real : OSR.Rubi.S4_1_4_2.rule4.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S4_1_4_2.rule4_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0))]
    (by simp [OSR.Rubi.S4_1_4_2.rule4, OSR.Rubi.S4_1_4_2.rule4_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [OSR.Rubi.S4_1_4_2.rule4])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S4_1_4_2.rule4_nondegenerate_real

