module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.LowerUpperTopology
public import OSR.Calculus
public import OSR.Expr
public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C6.S6_1_11.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.General
public import OSR.Toolkit.HyperbolicSine
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S6_1_11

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_1_11_r13 with non-degeneracy conditions (numerically checked) -/
def rule13_nondegenerate : CRule where
  id := "integration.rubi_6_1_11_r13_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18322
  description := "RUBI 6.1.11 #13"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:13" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh.m#13"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule13_nondegenerate_real : rule13_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule13_nondegenerate.conditions rule13_nondegenerate.body rule13_nondegenerate.result rule13_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule13_nondegenerate.result) (rule13_nondegenerate.integrals[0]!.2) (lastCoefficient rule13_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule13_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule13_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule13_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g1 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule13_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g1
  have hmn : m = n - 1 := by
    have hr : (m:ℝ) = n-1 := by rw [← em, ← en]; linarith [g1]
    exact_mod_cast hr
  have g2 := hc (.gt (.int (-1)) (.var "p")) (by simp [rule13_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g2
  have G2 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g4 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule13_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g4
  have hd := hF.self_of_nhds
  trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at hd
  have src1 : p<0 → ((env "a" + (env "b" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → ((env "a" + (env "b" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : ((env "a" + (env "b" * ((t) ^ (n)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : m<0 → (env "e") ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S4 : m<0 → (env "e")≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : (env "e")≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigSimp [rule13_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef, d]
    rw [mul_zpow (env "e") t m, hmn]
    have step : ((env "a" + (env "b" * ((t) ^ (n)))))^(p+1) = ((env "a" + (env "b" * ((t) ^ (n)))))^p*((env "a" + (env "b" * ((t) ^ (n))))) := consecutive _ _ (Or.inr (by omega))
    rw [step]
    generalize ((env "a" + (env "b" * ((t) ^ (n)))))^p = P
    generalize (env "e")^(n-1) = E
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_6_1_11_r14 with non-degeneracy conditions (numerically checked) -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_6_1_11_r14_nondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18352
  description := "RUBI 6.1.11 #14"
  provenance := migrated "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:14" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh.m#14"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.Trig4Proofs Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (leftTerm rule14_nondegenerate.result) (rule14_nondegenerate.integrals[0]!.2) (lastCoefficient rule14_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rule14_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rule14_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rule14_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have intN3 : Interp.real.toInt? (-3:ℝ) = some (-3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : Interp.real.toInt? (-2:ℝ) = some (-2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : Interp.real.toInt? (-1:ℝ) = some (-1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : Interp.real.toInt? (0:ℝ) = some (0) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : Interp.real.toInt? (1:ℝ) = some (1) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : Interp.real.toInt? (2:ℝ) = some (2) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : Interp.real.toInt? (3:ℝ) = some (3) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : Interp.real.toInt? (4:ℝ) = some (4) := (Interp.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : Interp.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : Interp.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : Interp.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : Interp.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g1 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rule14_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g1
  have hmn : m = n - 1 := by
    have hr : (m:ℝ) = n-1 := by rw [← em, ← en]; linarith [g1]
    exact_mod_cast hr
  have g2 := hc (.gt (.int (-1)) (.var "p")) (by simp [rule14_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g2
  have G2 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g4 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rule14_nondegenerate])
  trigSimp [Cond.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g4
  have hd := hF.self_of_nhds
  trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at hd
  have src1 : p<0 → ((env "a" + (env "b" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → ((env "a" + (env "b" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : ((env "a" + (env "b" * ((t) ^ (n)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : m<0 → (env "e") ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S4 : m<0 → (env "e")≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : (env "e")≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : Interp.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : Interp.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigSimp [rule14_nondegenerate, Defined, Ok, leftTerm, lastCoefficient, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef, d]
    rw [mul_zpow (env "e") t m, hmn]
    have step : ((env "a" + (env "b" * ((t) ^ (n)))))^(p+1) = ((env "a" + (env "b" * ((t) ^ (n)))))^p*((env "a" + (env "b" * ((t) ^ (n))))) := consecutive _ _ (Or.inr (by omega))
    rw [step]
    generalize ((env "a" + (env "b" * ((t) ^ (n)))))^p = P
    generalize (env "e")^(n-1) = E
    generalize t^(n-1) = T
    field_simp
    grobner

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

theorem split_pow {K : Type} [Field K] (a b w : K) (n p : ℤ) (hw : w ≠ 0) :
    (a + b * w ^ n) ^ p = w ^ (n * p) * (b + a * (w ^ n)⁻¹) ^ p := by
  rw [Toolkit.split_eq a b w n hw, mul_zpow, zpow_mul]

theorem split_ne {K : Type} [Field K] (a b w : K) (n : ℤ) (hw : w ≠ 0)
    (h : a + b * w ^ n ≠ 0) : b + a * (w ^ n)⁻¹ ≠ 0 := by
  intro h0; apply h; rw [Toolkit.split_eq a b w n hw, h0, mul_zero]

theorem rule7_real : rule7.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule7.conditions rule7.body rule7.result rule7.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule7, Defined, eval, Interp.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule7, Defined, eval, Interp.real, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule7])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule7, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule7, Defined, eval, recEnv]
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule7.integrals.map (·.1)) Φ "x" w) rule7.result) = Φ "I1" := by
      funext w; simp [rule7, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule7, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule7, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [split_pow _ _ _ _ _ ht0])
      | (rw [split_pow _ _ _ _ _ ht0])
      | (left; rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rule7_complex : rule7.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule7.conditions rule7.body rule7.result rule7.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule7, Defined, eval, Interp.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule7, Defined, eval, Interp.complex, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule7])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule7, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule7, Defined, eval, recEnv]
  · simp only [rule7, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule7.integrals.map (·.1)) Φ "x" w) rule7.result) = Φ "I1" := by
      funext w; simp [rule7, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule7, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule7, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [split_pow _ _ _ _ _ ht0])
      | (rw [split_pow _ _ _ _ _ ht0])
      | (left; rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rule8_real : rule8.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule8.conditions rule8.body rule8.result rule8.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.real, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule8])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule8, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule8, Defined, eval, recEnv]
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule8.integrals.map (·.1)) Φ "x" w) rule8.result) = Φ "I1" := by
      funext w; simp [rule8, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule8, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule8, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [split_pow _ _ _ _ _ ht0])
      | (rw [split_pow _ _ _ _ _ ht0])
      | (left; rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rule8_complex : rule8.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule8.conditions rule8.body rule8.result rule8.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule8, Defined, eval, Interp.complex, hk_n, hk_p] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule8])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule8, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule8, Defined, eval, recEnv]
  · simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule8.integrals.map (·.1)) Φ "x" w) rule8.result) = Φ "I1" := by
      funext w; simp [rule8, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule8, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn'] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule8, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn']
    first
      | (left; rw [split_pow _ _ _ _ _ ht0])
      | (rw [split_pow _ _ _ _ _ ht0])
      | (left; rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (rw [split_pow _ _ _ _ _ ht0]; simp [zpow_neg])
      | (trace_state; sorry)

theorem rule19_real : rule19.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule19.conditions rule19.body rule19.result rule19.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule19, Defined, eval, Interp.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule19, Defined, eval, Interp.real, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule19, Defined, eval, Interp.real, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule19])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule19, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule19, Defined, eval, recEnv]
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule19.integrals.map (·.1)) Φ "x" w) rule19.result) = Φ "I1" := by
      funext w; simp [rule19, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule19, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule19, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

theorem rule19_complex : rule19.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule19.conditions rule19.body rule19.result rule19.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule19, Defined, eval, Interp.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule19, Defined, eval, Interp.complex, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule19, Defined, eval, Interp.complex, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule19])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule19, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule19, Defined, eval, recEnv]
  · simp only [rule19, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule19.integrals.map (·.1)) Φ "x" w) rule19.result) = Φ "I1" := by
      funext w; simp [rule19, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule19, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule19, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

theorem rule20_real : rule20.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule20.conditions rule20.body rule20.result rule20.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule20, Defined, eval, Interp.real, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule20, Defined, eval, Interp.real, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule20, Defined, eval, Interp.real, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule20])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℝ) := (intValue?_eq _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule20, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule20, Defined, eval, recEnv]
  · simp only [rule20, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.real (recEnv env (rule20.integrals.map (·.1)) Φ "x" w) rule20.result) = Φ "I1" := by
      funext w; simp [rule20, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule20, Defined, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule20, eval, Interp.real, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

theorem rule20_complex : rule20.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rule20.conditions rule20.body rule20.result rule20.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rule20, Defined, eval, Interp.complex, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rule20, Defined, eval, Interp.complex, hk_n, hk_p] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rule20, Defined, eval, Interp.complex, hk_n, hk_p, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq _ _).1 hk_p
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rule20])
    simp only [Cond.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [Interp.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2 | exact_mod_cast h.2.2 | (trace_state; sorry)
  have hnp : intValue? (env "n" * env "p") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hpn : intValue? (env "p" * env "n") = some (kn * kp) := (intValue?_eq _ _).2 (by rw [hkn, hkp]; push_cast; ring)
  have hmn : intValue? (-1 * env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hmn' : intValue? (-env "n") = some (-kn) := (intValue?_eq _ _).2 (by rw [hkn]; push_cast; ring)
  have hkm : env "m" = (km : ℂ) := (intValue?_eq _ _).1 hk_m
  have hmnp : intValue? (env "m" + env "n" * env "p") = some (km + kn * kp) := (intValue?_eq _ _).2 (by rw [hkm, hkn, hkp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule20, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rule20, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at hw ⊢
    have hw0 : w ≠ 0 := by first | exact hw.1 hn0 | exact hw.2.1 hn0 | exact hw.1.1 hn0 | exact (hw.1.1 hn0).2 | exact hw.1.2 hn0 | exact (hw.1.2 hn0) | (trace_state; sorry)
    have hA := split_ne (env "a") (env "b") w kn hw0
    first | tauto | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rule20, Defined, eval, recEnv]
  · simp only [rule20, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval Interp.complex (recEnv env (rule20.integrals.map (·.1)) Φ "x" w) rule20.result) = Φ "I1" := by
      funext w; simp [rule20, eval, recEnv]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht := hF.self_of_nhds
    simp [rule20, Defined, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp] at ht
    have ht0 : t ≠ 0 := by first | exact ht.1 hn0 | exact ht.2.1 hn0 | exact ht.1.1 hn0 | exact (ht.1.1 hn0).2 | exact ht.1.2 hn0 | (trace_state; sorry)
    simp [rule20, eval, Interp.complex, hk_n, hk_p, hnp, hpn, hmn, hmn', hk_m, hmnp]
    first
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; ring)
      | (left; rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (rw [split_pow _ _ _ _ _ ht0, zpow_add₀ ht0]; simp [zpow_neg]; ring)
      | (trace_state; sorry)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.1.11 #19: reversing a binomial with integer exponents. -/
theorem rubi6111r19_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule19.conditions
      rule19.body rule19.result
      rule19.integrals := by
  intro env hcs t hF
  simp [rule19, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rule19_fractional_real : rule19.HoldsF .real :=
  rubi6111r19_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule19_fractional_complex : rule19.HoldsF .complex :=
  rubi6111r19_holdsF Interp.complex PowerExt.complex PowerCalc.complex

/-- 6.1.11 #20: reversing a binomial with integer exponents. -/
theorem rubi6111r20_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule20.conditions
      rule20.body rule20.result
      rule20.integrals := by
  intro env hcs t hF
  simp [rule20, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨⟨j, hj⟩, -, ⟨k, hk⟩, -⟩ := hcs
  have hj := (I.toInt?_eq _ _).1 hj
  have hk := (I.toInt?_eq _ _).1 hk
  subst hj hk
  have e1 : m + (k : 𝕜) * j = m + ((k * j : ℤ) : 𝕜) := by push_cast; ring
  have e2 : -(k : 𝕜) = ((-k : ℤ) : 𝕜) := by push_cast; ring
  have hB (x : 𝕜) (hx : x ≠ 0) : b + a * x ^ (-k) = (a + b * x ^ k) * (x ^ k)⁻¹ := by
    rw [zpow_neg, add_mul, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero k hx)]
    ring
  rw [e1, e2]
  simp only [K.pow_int] at *
  refine ⟨⟨⟨hb1.mono fun x h => K.shift_defined _ _ _ h,
    hb1.mono fun x h => K.int_defined _ _ (K.ne_zero _ _ h), (hb1.and hb3).mono fun x h =>
      K.int_defined _ _ ?_⟩, hb4⟩, fun Φ h1 => h1.congr_deriv ?_⟩
  · have hx := K.ne_zero _ _ h.1
    rw [hB x hx]
    exact mul_ne_zero (K.ne_zero _ _ h.2) (inv_ne_zero (zpow_ne_zero k hx))
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  rw [hB t ht, K.pow_add_int _ _ _ ht, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

theorem rule20_fractional_real : rule20.HoldsF .real :=
  rubi6111r20_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule20_fractional_complex : rule20.HoldsF .complex :=
  rubi6111r20_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #13: raising `p` by 1. -/
theorem rubi6111r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule13_nondegenerate.conditions
      rule13_nondegenerate.body rule13_nondegenerate.result
      rule13_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule13_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.cosh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule13_nondegenerate_fractional_real : rule13_nondegenerate.HoldsF .real :=
  rubi6111r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule13_nondegenerate_fractional_complex : rule13_nondegenerate.HoldsF .complex :=
  rubi6111r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 6.1.11 #14: raising `p` by 1. -/
theorem rubi6111r14Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (al : PowerAlg I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body rule14_nondegenerate.result
      rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined Op1.sinh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp' (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp' (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (chain (f := fun v => c + d * v) (fc.cosh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_shift hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlg.combo K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  rubi6111r14Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real PowerAlg.real
    Toolkit.real_ne_of_one_lt_or_lt_neg_one

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  rubi6111r14Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    PowerAlg.complex Toolkit.complex_ne_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #1: rewriting as another integral. -/
theorem rubi6111r1_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule1.conditions
      rule1.body rule1.result
      rule1.integrals := by
  intro env hcs t hF
  simp [rule1, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule1_fractional_real : rule1.HoldsF .real :=
  rubi6111r1_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule1_fractional_complex : rule1.HoldsF .complex :=
  rubi6111r1_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #2: rewriting as another integral. -/
theorem rubi6111r2_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule2.conditions
      rule2.body rule2.result
      rule2.integrals := by
  intro env hcs t hF
  simp [rule2, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule2_fractional_real : rule2.HoldsF .real :=
  rubi6111r2_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule2_fractional_complex : rule2.HoldsF .complex :=
  rubi6111r2_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #5: rewriting as another integral. -/
theorem rubi6111r5_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule5.conditions
      rule5.body rule5.result
      rule5.integrals := by
  intro env hcs t hF
  simp [rule5, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule5_fractional_real : rule5.HoldsF .real :=
  rubi6111r5_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule5_fractional_complex : rule5.HoldsF .complex :=
  rubi6111r5_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #6: rewriting as another integral. -/
theorem rubi6111r6_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule6.conditions
      rule6.body rule6.result
      rule6.integrals := by
  intro env hcs t hF
  simp [rule6, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rule6_fractional_real : rule6.HoldsF .real :=
  rubi6111r6_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule6_fractional_complex : rule6.HoldsF .complex :=
  rubi6111r6_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #9: rewriting as the same integral. -/
theorem rubi6111r9_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule9.conditions
      rule9.body rule9.result
      rule9.integrals := by
  intro env _ t hF
  simp [rule9, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule9_fractional_real : rule9.HoldsF .real :=
  rubi6111r9_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule9_fractional_complex : rule9.HoldsF .complex :=
  rubi6111r9_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #10: rewriting as the same integral. -/
theorem rubi6111r10_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule10.conditions
      rule10.body rule10.result
      rule10.integrals := by
  intro env _ t hF
  simp [rule10, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule10_fractional_real : rule10.HoldsF .real :=
  rubi6111r10_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule10_fractional_complex : rule10.HoldsF .complex :=
  rubi6111r10_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #11: rewriting as another integral. -/
theorem rubi6111r11_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule11.conditions
      rule11.body rule11.result
      rule11.integrals := by
  intro env hcs t hF
  simp [rule11, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule11_fractional_real : rule11.HoldsF .real :=
  rubi6111r11_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule11_fractional_complex : rule11.HoldsF .complex :=
  rubi6111r11_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #12: rewriting as another integral. -/
theorem rubi6111r12_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule12.conditions
      rule12.body rule12.result
      rule12.integrals := by
  intro env hcs t hF
  simp [rule12, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule12_fractional_real : rule12.HoldsF .real :=
  rubi6111r12_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule12_fractional_complex : rule12.HoldsF .complex :=
  rubi6111r12_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #17: rewriting as another integral. -/
theorem rubi6111r17_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule17.conditions
      rule17.body rule17.result
      rule17.integrals := by
  intro env hcs t hF
  simp [rule17, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule17_fractional_real : rule17.HoldsF .real :=
  rubi6111r17_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule17_fractional_complex : rule17.HoldsF .complex :=
  rubi6111r17_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #18: rewriting as another integral. -/
theorem rubi6111r18_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (fc : FunCalc I) (oc : OrdCalc I) :
    AntiderivRecHoldsF I P "x" rule18.conditions
      rule18.body rule18.result
      rule18.integrals := by
  intro env hcs t hF
  simp [rule18, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hi2, hi3, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn Op1.sinh (c + d * t) = sh1 at *
  generalize I.fn Op1.cosh (c + d * t) = ch1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rule18_fractional_real : rule18.HoldsF .real :=
  rubi6111r18_holdsF Interp.real PowerExt.real PowerCalc.real FunCalc.real OrdCalc.real

theorem rule18_fractional_complex : rule18.HoldsF .complex :=
  rubi6111r18_holdsF Interp.complex PowerExt.complex PowerCalc.complex FunCalc.complex
    OrdCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #21: rewriting as the same integral. -/
theorem rubi6111r21_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule21.conditions
      rule21.body rule21.result
      rule21.integrals := by
  intro env _ t hF
  simp [rule21, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule21_fractional_real : rule21.HoldsF .real :=
  rubi6111r21_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule21_fractional_complex : rule21.HoldsF .complex :=
  rubi6111r21_holdsF Interp.complex PowerExt.complex PowerCalc.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #22: rewriting as the same integral. -/
theorem rubi6111r22_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P) :
    AntiderivRecHoldsF I P "x" rule22.conditions
      rule22.body rule22.result
      rule22.integrals := by
  intro env _ t hF
  simp [rule22, DefinedF, evalF, recEnv] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rule22_fractional_real : rule22.HoldsF .real :=
  rubi6111r22_holdsF Interp.real PowerExt.real PowerCalc.real

theorem rule22_fractional_complex : rule22.HoldsF .complex :=
  rubi6111r22_holdsF Interp.complex PowerExt.complex PowerCalc.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule3_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule3.conditions rule3.body rule3.result rule3.integrals := by
  refine L.reduction (derivative% rule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .sinh (c + d * x) = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_fractional_real : rule3.HoldsF .real := rule3_reduction Laws.real .real

theorem rule3_fractional_complex : rule3.HoldsF .complex := rule3_reduction Laws.complex .complex

theorem rule3_listRule3_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule3_listRule3.conditions rule3_listRule3.body
        rule3_listRule3.result rule3_listRule3.integrals := by
  refine L.reduction (derivative% rule3_listRule3) rfl (by decide) fun env hc x hF => ?_
  simp only [rule3_listRule3, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .sinh (c + d * x) = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule3_listRule3_fractional_real : rule3_listRule3.HoldsF .real :=
    rule3_listRule3_reduction Laws.real .real

theorem rule3_listRule3_fractional_complex : rule3_listRule3.HoldsF .complex :=
    rule3_listRule3_reduction Laws.complex .complex

theorem rule4_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule4.conditions rule4.body rule4.result rule4.integrals := by
  refine L.reduction (derivative% rule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .cosh (c + d * x) = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_fractional_real : rule4.HoldsF .real := rule4_reduction Laws.real .real

theorem rule4_fractional_complex : rule4.HoldsF .complex := rule4_reduction Laws.complex .complex

theorem rule4_listRule4_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule4_listRule4.conditions rule4_listRule4.body
        rule4_listRule4.result rule4_listRule4.integrals := by
  refine L.reduction (derivative% rule4_listRule4) rfl (by decide) fun env hc x hF => ?_
  simp only [rule4_listRule4, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, Ho1, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp2 := L.int_pow (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹
      * x) (1 - k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.int_pow (v := x) (e := -1
      * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.fn .cosh (c + d * x) = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule4_listRule4_fractional_real : rule4_listRule4.HoldsF .real :=
    rule4_listRule4_reduction Laws.real .real

theorem rule4_listRule4_fractional_complex : rule4_listRule4.HoldsF .complex :=
    rule4_listRule4_reduction Laws.complex .complex

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, -, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹
      * x)) 1 (1 - k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.fn .sinh (c + d * x) = X4 at *
  generalize I.fn .cosh (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule15_fractional_real : rule15.HoldsF .real := rule15_reduction Laws.real .real

theorem rule15_fractional_complex : rule15.HoldsF .complex := rule15_reduction Laws.complex .complex

theorem rule16_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, Smooth] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, -, Ho2, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6, H7⟩, H8⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹
      * x := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹
      * x)) 1 (1 - k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m
      * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz3 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2
      * b + a) := zpow_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1
      * (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.int_pow (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r := (x ^ k2
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, ⟨hp2.1, hp1.1, hp7.1⟩, L.sinh_defined _⟩,
      ⟨⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, L.cosh_defined _⟩, hn3⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.fn .cosh (c + d * x) = X4 at *
  generalize I.fn .sinh (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_reduction Laws.complex .complex

end

end OSR.Rubi.S6_1_11

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S6_1_11.rule13_listRule13_fractional_complex : OSR.Rubi.S6_1_11.rule13_listRule13.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_1_11.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_1_11.rule13_listRule13, OSR.Rubi.S6_1_11.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_1_11.rule13_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_1_11.rule13_listRule13_fractional_real : OSR.Rubi.S6_1_11.rule13_listRule13.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_1_11.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_1_11.rule13_listRule13, OSR.Rubi.S6_1_11.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_1_11.rule13_nondegenerate_fractional_real

theorem OSR.Rubi.S6_1_11.rule13_listRule13_real : OSR.Rubi.S6_1_11.rule13_listRule13.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_1_11.rule13_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_1_11.rule13_listRule13, OSR.Rubi.S6_1_11.rule13_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule13_listRule13])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_1_11.rule13_nondegenerate_real

theorem OSR.Rubi.S6_1_11.rule14_listRule14_fractional_complex : OSR.Rubi.S6_1_11.rule14_listRule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S6_1_11.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_1_11.rule14_listRule14, OSR.Rubi.S6_1_11.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S6_1_11.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S6_1_11.rule14_listRule14_fractional_real : OSR.Rubi.S6_1_11.rule14_listRule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S6_1_11.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_1_11.rule14_listRule14, OSR.Rubi.S6_1_11.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_1_11.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S6_1_11.rule14_listRule14_real : OSR.Rubi.S6_1_11.rule14_listRule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S6_1_11.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S6_1_11.rule14_listRule14, OSR.Rubi.S6_1_11.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [OSR.Rubi.S6_1_11.rule14_listRule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S6_1_11.rule14_nondegenerate_real
