module

public import Mathlib.Analysis.Real.Pi.Bounds
public import OSR.Calculus
public import OSR.Decide
public import OSR.Expr
public import OSR.FractionalPower.RealCounterexample
public import OSR.FractionalPower.Semantics
public import OSR.FractionalPower.Toolkit
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Interp
public import OSR.Registry
public import OSR.Rewrite
public import OSR.Rubi.C1.S1.Lemmas
public import OSR.Rubi.C1.S1_2.Lemmas
public import OSR.Rubi.C1.S1_2_3_2.Stated
public import OSR.Rubi.C1.S1_2_3_5.Stated
public import OSR.Rubi.Stated.Common
public import OSR.Rule
public import OSR.SymDeriv
public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.ComplexSquareRoots
public import OSR.Toolkit.HalfPower
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearCombinationRoots
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PowerSplit
public import OSR.Toolkit.PowerWeight
public import OSR.Toolkit.Provenance
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.Syntax
public import OSR.Toolkit.TrinomialProducts
public import OSR.Toolkit.WeakerConditions
public import OSRTest.Calculus

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi.S1_2_3_2

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rule27_real : rule27.Holds .real := by
  apply S1.invert
  intro env guards t source
  rcases hm : intValue? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rule27,Defined,eval,Interp.real,hm] at H
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rule27,Defined,eval,Interp.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rule27,Defined,eval,Interp.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rule27,Defined,eval,Interp.real,hp] at H
  have val := (intValue?_eq _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rule27])).2.2
    have H : env "n" < 0 := by simpa [eval,Interp.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule27])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq _ _).2 (by rw [val];push_cast;ring)
  have vm := (intValue?_eq _ _).1 hm
  have em : intValue? (env "m"+2)=some (jm+2) := (intValue?_eq _ _).2 (by rw [vm];push_cast;ring)
  have weight (w:ℝ) (hw:w≠0) : (w^(jm+2))⁻¹ = (w⁻¹)^jm*(w^2)⁻¹ := by
    rw [zpow_add₀ hw];simp;ring
  constructor
  · intro z hz
    normalise [rule27,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,eqj,enn,em,weight] at hz
    tauto
  · intro w w0 sourceW
    have weightNZ : w^(jm+2)≠0 := zpow_ne_zero _ w0
    normalise [rule27,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,eqj,enn,em,weight,w0] at sourceW
    normalise [rule27,Defined,eval,Interp.real,en,im,it,neg,zpow_neg,inv_zpow,hm,hn,hn2,hp,eqj,enn,em,weight,w0]
    constructor
    · tauto
    · ring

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

/-- integration.rubi_1_2_3_2_r13 with non-degeneracy conditions (numerically checked) -/
def rule17_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r13_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 12188
  description := "RUBI 1.2.3.2 #13"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#13"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.TrinomialProofs Filter Topology
local macro "exponentCast" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "domainConjunct" : tactic =>
  `(tactic| first | assumption | omega | (apply Or.inr; omega) | (apply Or.inl; assumption))
local macro "nonzeroExponent" : tactic =>
  `(tactic| first | omega | (intro h; subst_vars; simp_all))

set_option maxHeartbeats 1600000 in
theorem rule17_nondegenerate_real : rule17_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule17_nondegenerate.conditions rule17_nondegenerate.body rule17_nondegenerate.result rule17_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule17_nondegenerate.result) (rule17_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule17_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  rcases hp : Interp.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rule17_nondegenerate, Defined, eval, hp] at h
  have ep := (Interp.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule17_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : Interp.real.toInt? (env "p" + (1)) = some (p + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx4 : Interp.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx5 : Interp.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx6 : Interp.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rule17_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard4 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rule17_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, ep] at guard4
  have bound4 : p < (-1) := by exact_mod_cast guard4
  have guard5 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rule17_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard5
  have hdom := hF.self_of_nhds
  trinomialSimp [rule17_nondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "d" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "d"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "d" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "d" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "d" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rule17_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule17_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule17_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule17_nondegenerate, Ok, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule17_nondegenerate, Defined, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rule17_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [TrinomialProofs.doublePred]
    generalize (env "d"*t)^m = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hDelta : env "b"^2 + -(4*env "a"*env "c") ≠ 0 := by assumption
    field_simp
    ring_nf at hDelta ⊢
    field_simp (disch := first | assumption | (intro h; apply hDelta; linear_combination h))
    ring1

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_1_2_3_2_r16 with non-degeneracy conditions (numerically checked) -/
def rule20_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r16_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.pow (.var "d") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11983
  description := "RUBI 1.2.3.2 #16"
  provenance := migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymDeriv OSR.IntegrationNum1 OSR.TrinomialProofs Filter Topology

theorem rule20_nondegenerate_real : rule20_nondegenerate.Holds .real := by
  show AntiderivRecHolds Interp.real "x" rule20_nondegenerate.conditions rule20_nondegenerate.body rule20_nondegenerate.result rule20_nondegenerate.integrals
  refine antiderivRec_open Calc.real _ (TrinomialProofs.explicitPart rule20_nondegenerate.result) (rule20_nondegenerate.integrals.head!.2)
    (TrinomialProofs.coefficient rule20_nondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : Interp.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hm] at h
  have em := (Interp.real.toInt?_eq _ _).mp hm
  rcases hn : Interp.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rule20_nondegenerate, Defined, eval, hn] at h
  have en := (Interp.real.toInt?_eq _ _).mp hn
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule20_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hrel
  have hn2 : Interp.real.toInt? (env "n2") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hx0 : Interp.real.toInt? (env "m" + env "n") = some (m + n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em, en]; push_cast; ring)
  have hx1 : Interp.real.toInt? ((2) * env "n") = some (2*n) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [en]; push_cast; ring)
  have hx2 : Interp.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; push_cast; ring)
  have hx3 : Interp.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (Interp.real.toInt?_eq _ _).mpr (by simp only [em]; ring)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rule20_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.int (-1)) (.var "m")) (by simp [rule20_nondegenerate])
  simp [Cond.Holds, Defined, eval, Interp.real, em] at guard3
  have bound3 : m < (-1) := by exact_mod_cast guard3
  have guard4 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rule20_nondegenerate])
  simp [Cond.Holds, Defined, eval] at guard4
  have hdom := hF.self_of_nhds
  trinomialSimp [rule20_nondegenerate, Defined, eval, hm, hn, hn2, hx0, hx1, hx2, hx3, Toolkit.real_zpow_two_mul] at hdom
  obtain ⟨⟨ha,hd⟩,hden⟩ := guard4
  have tne : t ≠ 0 := by exact (hdom.1 (by omega)).2
  have dtn := mul_ne_zero hd tne
  have dn := zpow_ne_zero n hd
  have Q : env "a" + env "b"*t^n + env "c"*(t^n)^2 ≠ 0 := by tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [TrinomialProofs.coefficient, rule20_nondegenerate, Defined, eval, hn, ha, hd, dn]
  · simp [TrinomialProofs.explicitPart, rule20_nondegenerate, Ok, eval, Expr.varList, hx2, ha,hd,tne,hden]
  · simp [TrinomialProofs.explicitPart, rule20_nondegenerate, Defined, eval, hx2, ha,hd,tne,hden]
  · simp [rule20_nondegenerate, Ok, eval, Expr.varList, hx0, hn, hx1, Toolkit.real_zpow_two_mul, tne, hd, Q]
  · simp [rule20_nondegenerate, Defined, eval, hx0, hn, hx1, Toolkit.real_zpow_two_mul, tne, hd, Q]
  · trinomialSimp [rule20_nondegenerate, TrinomialProofs.explicitPart, TrinomialProofs.coefficient, eval, d, hn,hm,hn2,hx0,hx1,hx2,hx3,Toolkit.real_zpow_two_mul]
    rw [zpow_add₀ dtn m n, mul_zpow (env "d") t n]
    generalize htn : t ^ n = T at Q ⊢
    generalize (env "d" * t) ^ m = P
    field_simp [ha, hd, hden, dn, Q]
    linear_combination P * mul_inv_cancel₀ Q

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec104_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec104_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi_1_2_3_2_r10 with NeQ[Multiply[d, Add[m, Multiply[2, n, p], 1]], 0] -/
def rule14_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r10_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "p"), .gt (.var "p") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0)]
  priority := 9221
  description := "rubi_1_2_3_2_r10 with NeQ[Multiply[d, Add[m, Multiply[2, n, p], 1]], 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:10" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#10"

/-- rubi_1_2_3_2_r18 with NeQ[Multiply[c, Add[m, Multiply[-1, 2, n], 1]], 0]; NeQ[c, 0] -/
def rule22_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r18_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .mul (.int 2) (.var "n")))) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9222
  description := "rubi_1_2_3_2_r18 with NeQ[Multiply[c, Add[m, Multiply[-1, 2, n], 1]], 0]; NeQ[c, 0]"
  provenance := Helpers.migrated "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi1232r10Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule14_nondegenerate.conditions rule14_nondegenerate.body rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule14_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule14_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule14_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule14_nondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rule14_nondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ej21 : I.toInt? (2 * env "n" + -1 * 1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej21' : I.toInt? (2 * env "n" + -1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ek2 : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek2' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21 : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hY := hasDerivAt_zpow j t (Or.inr (by omega))
  have hQd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2)) (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
    ((hY.const_mul (env "b")).const_add (env "a")).add ((hY.pow 2).const_mul (env "c"))
  have rtj : t ^ j = t ^ (j - 1) * t := by
    rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have gp := hc (.gt (.var "p") (.int 0)) (by simp [rule14_nondegenerate])
  have hq : 0 < q := by
    simp only [Cond.Holds, Defined, eval, true_and] at gp; rw [h_p] at gp; exact ord _ _ (by simpa using gp)
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hA0 := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0)) (by simp [rule14_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hK0 := hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [rule14_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hK0
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule14_nondegenerate.body → (k < 0 → (env "d" * w) ≠ 0) := by
    intro w h
    simp [rule14_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', hj0, hj2, hq0] at h
    first | exact fun hk => mul_ne_zero (h hk).1 (h hk).2 | exact fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', hj0, hj2, hq1]
    first | done | exact fun hk => ⟨left_ne_zero_of_mul (h1 hk), right_ne_zero_of_mul (h1 hk)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [rule14_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', hj0, hj2, hq0, hA0, hK0]
    first | done | exact fun hk => right_ne_zero_of_mul (h1 (by omega)) | exact fun hk => ⟨left_ne_zero_of_mul (h1 (by omega)), right_ne_zero_of_mul (h1 (by omega))⟩ | (trace_state; sorry)
  · simp only [rule14_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE' := hBody t hF.self_of_nhds
    have hE0 : (env "d" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hE' h)
      · exact Or.inr (by omega)
    have hE1 : (env "d" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ k * (2 * env "a" + env "b" * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1']
    have hEF : eval I (Function.update env "x" t) rule14_nondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rule14_nondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1']
    have hfun : (fun w => eval I (recEnv env (rule14_nondegenerate.integrals.map (·.1)) Φ "x" w) rule14_nondegenerate.result) =
        fun w => (env "d" * w) ^ (k + 1) * (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ^ q * (env "d" * (env "m" + 2 * env "n" * env "p" + 1))⁻¹ +
          env "n" * env "p" * (env "m" + 2 * env "n" * env "p" + 1)⁻¹ * Φ "I1" w := by
      funext w
      simp [rule14_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, ep1, ep1', -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) ((hasDerivAt_id' t).const_mul (env "d"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hQd
    refine (((hEp.mul hQp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hE0, show (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ q = (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "d" * t) ^ k = Ek
    generalize (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2) ^ (q - 1) = Qp
    rw [rtj]
    generalize t ^ (j - 1) = T1
    simp only [h_m, h_n, h_p] at *
    casesm* _ ∧ _
    generalize hKe : (k : 𝕜) + 2 * (j : 𝕜) * (q : 𝕜) + 1 = K at *
    field_simp
    rw [← hKe]
    push_cast
    ring

theorem rubi1232r18Nondeg_holds [CharZero 𝕜] (I : Interp 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    AntiderivRecHolds I "x" rule22_nondegenerate.conditions rule22_nondegenerate.body rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rule22_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rule22_nondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rule22_nondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rule22_nondegenerate, Defined, eval, hk_m, hk_n] at h
  have hk_p : I.toInt? (-1 : 𝕜) = some (-1) := Toolkit.toInt_neg_one I
  have h_p : True := trivial
  let q : ℤ := 0
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 0 < j := by
    simp only [Cond.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ej21 : I.toInt? (2 * env "n" + -1 * 1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej21' : I.toInt? (2 * env "n" + -1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ek2 : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek2' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21 : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hY := hasDerivAt_zpow j t (Or.inr (by omega))
  have hQd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2)) (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
    ((hY.const_mul (env "b")).const_add (env "a")).add ((hY.pow 2).const_mul (env "c"))
  have rtj : t ^ j = t ^ (j - 1) * t := by
    rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rule22_nondegenerate])
  have hk : 2 * j - 1 < k := by
    simp only [Cond.Holds, Defined, eval, true_and] at gm; rw [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa [sub_eq_add_neg] using gm)
  have hk0 : ¬ k < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hj21 : ¬ 2 * j - 1 < 0 := by omega
  have hA0 := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0)) (by simp [rule22_nondegenerate])
  simp [Cond.Holds, Defined, eval] at hA0
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rule22_nondegenerate]); simpa [Cond.Holds, Defined, eval] using h
  have hBody : ∀ w, Defined I (Function.update env "x" w) rule22_nondegenerate.body → (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ≠ 0 := by
    intro w h
    simp [rule22_nondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hk0] at h
    first | exact h | exact h.2 | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rule22_nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hkj, h1]
  · filter_upwards [hF] with w hw
    simp [rule22_nondegenerate, Defined, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hj21, hkj1, hA0, hc0]
  · simp only [rule22_nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 := hBody t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (k - 2 * j) * (env "a" + env "b" * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rule22_nondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2)⁻¹ := by
      simp [rule22_nondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (recEnv env (rule22_nondegenerate.integrals.map (·.1)) Φ "x" w) rule22_nondegenerate.result) =
        fun w => env "d" ^ (2 * j - 1) * (env "d" * w) ^ (k - 2 * j + 1) * (env "c" * (env "m" + -1 * 2 * env "n" + 1))⁻¹ +
          -1 * env "d" ^ (2 * j) * (env "c")⁻¹ * Φ "I1" w := by
      funext w
      simp [rule22_nondegenerate, eval, recEnv, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k - 2 * j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "d"))
    refine (((hEp.const_mul (env "d" ^ (2 * j - 1))).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have za : ∀ (A : 𝕜) (x y : ℤ), 0 ≤ x → 0 ≤ y → A ^ (x + y) = A ^ x * A ^ y := by
      intro A x y hx hy
      lift x to ℕ using hx
      lift y to ℕ using hy
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    rw [show (env "d" * t) ^ k = (env "d" * t) ^ (k - 2 * j) * (env "d" * t) ^ (2 * j) by rw [← za _ _ _ (by omega) (by omega)]; congr 1; ring,
      mul_zpow (env "d") t (2 * j), hsq t,
      show env "d" ^ (2 * j) = env "d" ^ (2 * j - 1) * env "d" by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "d" * t) ^ (k - 2 * j) = Ek
    generalize env "d" ^ (2 * j - 1) = D1
    generalize t ^ j = Y at hQ0 ⊢
    simp only [h_m, h_n] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

theorem rule14_nondegenerate_real : rule14_nondegenerate.Holds .real := rubi1232r10Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule14_nondegenerate_complex : rule14_nondegenerate.Holds .complex := rubi1232r10Nondeg_holds Interp.complex Interp.complex_lt_rat

theorem rule22_nondegenerate_real : rule22_nondegenerate.Holds .real := rubi1232r18Nondeg_holds Interp.real Interp.real_lt_rat

theorem rule22_nondegenerate_complex : rule22_nondegenerate.Holds .complex := rubi1232r18Nondeg_holds Interp.complex Interp.complex_lt_rat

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
attribute [local simp] _root_.OSR.Rubi.S1_2_3_2.rule14 _root_.OSR.Rubi.S1_2_3_2.rule22
  _root_.OSR.Rubi.S1_2_3_2.rule17 _root_.OSR.Rubi.S1_2_3_2.rule20 _root_.OSR.Rubi.S1_2_3_5.rule2
  _root_.OSR.Rubi.S1_2_3_5.rule3 _root_.OSR.Rubi.S1_2_3_5.rule5 _root_.OSR.Rubi.S1_2_3_5.rule6
  _root_.OSR.Rubi.S1_2_3_5.rule7 _root_.OSR.Rubi.S1_2_3_5.rule8
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.2 #10: lowering the exponent of the trinomial. -/
theorem rubi1232r10Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule14_nondegenerate.conditions
      rule14_nondegenerate.body
      rule14_nondegenerate.result rule14_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule14_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, -, -, hs, hdd, -⟩ := hcs
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX, hN⟩, ⟨hN, hN2⟩, hT.mono fun x h => K.defined_add_neg_one h⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, ⟨hN, hN2⟩, hT⟩, Or.inl ⟨hdd, hs⟩⟩, Or.inl hs⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_scale hXi.self_of_nhds).mul (Toolkit.hasDerivAt_pow_trinomial K hN0
    hN2.self_of_nhds hT.self_of_nhds)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : m + 2 * n * p + 1 = s at *
  field_simp
  subst hz hr
  ring

theorem rule14_nondegenerate_fractional_real : rule14_nondegenerate.HoldsF .real :=
  rubi1232r10Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule14_nondegenerate_fractional_complex : rule14_nondegenerate.HoldsF .complex :=
  rubi1232r10Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.2 #13: raising the exponent of the trinomial. -/
theorem rubi1232r13Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule17_nondegenerate.conditions
      rule17_nondegenerate.body
      rule17_nondegenerate.result rule17_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule17_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, -, -, hk, hD⟩ := hcs
  obtain ⟨⟨⟨ha, hdd⟩, hn⟩, hp⟩ := id hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX, ⟨hN, hN2⟩, hTi⟩, hN⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hTi⟩,
    Or.inl ⟨hk, hD⟩⟩, Or.inl ⟨⟨⟨ha, hn⟩, hp⟩, hD⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_scale hXi.self_of_nhds).mul (((K.hasDerivAt_var hN0).const_mul
    _).const_add _)).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rule17_nondegenerate_fractional_real : rule17_nondegenerate.HoldsF .real :=
  rubi1232r13Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule17_nondegenerate_fractional_complex : rule17_nondegenerate.HoldsF .complex :=
  rubi1232r13Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.2 #16: raising the exponent of `d x` by `n`. -/
theorem rubi1232r16Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule20_nondegenerate.conditions
      rule20_nondegenerate.body
      rule20_nondegenerate.result rule20_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule20_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, ⟨k, hk⟩, -, -, ⟨ha, hdd⟩, hm⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hT0 := K.ne_of_closed_neg_one hT.self_of_nhds
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX.mono fun x h => K.shift_defined _ _ k h, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 =>
    ⟨⟨⟨hXi, Or.inl ⟨⟨ha, hdd⟩, hm⟩⟩, K.int_defined d k hd, Or.inl ⟨ha, ?_⟩⟩, ?_⟩⟩
  · rw [K.pow_int]
    exact zpow_ne_zero k hd
  refine (((K.hasDerivAt_scale hXi.self_of_nhds).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_int _ _ k hX0]
  rw [hx2] at hT0 ⊢
  simp only [K.pow_int] at *
  rw [mul_zpow]
  have hD := zpow_ne_zero k hd
  generalize d ^ k = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  field_simp
  subst hz
  ring

theorem rule20_nondegenerate_fractional_real : rule20_nondegenerate.HoldsF .real :=
  rubi1232r16Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule20_nondegenerate_fractional_complex : rule20_nondegenerate.HoldsF .complex :=
  rubi1232r16Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

omit [CharZero 𝕜] in
/-- 1.2.3.2 #18: lowering the exponent of `d x` by `2 n`. -/
theorem rubi1232r18Nondeg_holdsF (I : Interp 𝕜) (P : PowerExt I) (K : PowerCalc I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    AntiderivRecHoldsF I P "x" rule22_nondegenerate.conditions
      rule22_nondegenerate.body
      rule22_nondegenerate.result rule22_nondegenerate.integrals := by
  intro env hcs t hF
  simp [rule22_nondegenerate, CondF, DefinedF, evalF, recEnv] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, ⟨k, hk⟩, -, -, ⟨hc, hm⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_of_closed_neg_one hT.self_of_nhds
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have e1 : m + -(2 * (k : 𝕜)) = m + ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  have e2 : m + ((-(2 * k) : ℤ) : 𝕜) + 1 = m + ((-(2 * k) + 1 : ℤ) : 𝕜) := by push_cast; ring
  have e3 : 2 * (k : 𝕜) + -1 = ((2 * k + -1 : ℤ) : 𝕜) := by push_cast; ring
  have e4 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXi := hX.mono fun x h => K.shift_defined (d * x) m (-(2 * k)) h
  have hXj := hX.mono fun x h => e2 ▸ K.shift_defined (d * x) m (-(2 * k) + 1) h
  simp only [e1] at *
  refine ⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 => ⟨⟨⟨⟨e3 ▸ K.int_defined d _ hd, hXj⟩,
    Or.inl ⟨hc, hm⟩⟩, e4 ▸ K.int_defined d _ hd, Or.inl hc⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_scale hXj.self_of_nhds).const_mul _).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_int _ _ _ hX0]
  rw [hx2] at hT0 ⊢
  rw [e3, e4]
  simp only [K.pow_int] at *
  have h5 : (d * t) ^ (-(2 * k)) * d ^ (2 * k) * (t ^ k) ^ 2 = 1 := by
    rw [zpow_neg, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    have := zpow_ne_zero (2 * k) hd
    have := zpow_ne_zero (2 * k) ht
    push_cast
    field_simp
  rw [zpow_add₀ hd, zpow_neg_one]
  generalize (d * t) ^ (-(2 * k)) = Z at *
  generalize d ^ (2 * k) = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize m + ((-(2 * k) : ℤ) : 𝕜) + 1 = s at *
  trans X * (Z * D * Y ^ 2) * (a + b * Y + c * Y ^ 2)⁻¹
  · generalize hz : a + b * Y + c * Y ^ 2 = z at *
    field_simp
    subst hz
    ring
  · rw [h5, mul_one]

theorem rule22_nondegenerate_fractional_real : rule22_nondegenerate.HoldsF .real :=
  rubi1232r18Nondeg_holdsF Interp.real PowerExt.real PowerCalc.real Toolkit.real_pow_add_mul_intCast

theorem rule22_nondegenerate_fractional_complex : rule22_nondegenerate.HoldsF .complex :=
  rubi1232r18Nondeg_holdsF Interp.complex PowerExt.complex PowerCalc.complex Toolkit.complex_pow_add_mul_intCast

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rule5_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule5.x rule5.conditions rule5.body rule5.result
      rule5.integrals rule5.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .factor_mul (fun _ => power_factor (hc _ (List.mem_of_getElem? (i := 1)
    rfl))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var rfl)
    (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule5_fractional_real : CRule.HoldsF rule5 .real :=
  rule5_substF PowerCalc.real PowerAlg.real

theorem rule5_fractional_complex : CRule.HoldsF rule5 .complex :=
  rule5_substF PowerCalc.complex PowerAlg.complex

theorem rule8_substF {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (K : PowerCalc I P)
    (A : PowerAlg I P) : AntiderivSubstHoldsF I P rule8.x rule8.conditions rule8.body rule8.result
      rule8.integrals rule8.substs :=
  antiderivSubstHoldsF_power K A "n" (by decide) (fun _ hc => ne_zero_of_ne (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.power K A hv (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) .power_self)) (.app2 _ (.var rfl)
    (.power_two K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl))))) (.var rfl) (by decide))

theorem rule8_fractional_real : CRule.HoldsF rule8 .real :=
  rule8_substF PowerCalc.real PowerAlg.real

theorem rule8_fractional_complex : CRule.HoldsF rule8 .complex :=
  rule8_substF PowerCalc.complex PowerAlg.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule18_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, ⟨k2, rfl⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (2 * k1 - 1) = (d ^ k1) ^ 2
      * d⁻¹ := zpow_shift (n := k1) H3 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1) ^ 2 * d⁻¹) (2
      * k1 - 1) (H3)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹
      * d := zpow_shift (n := k1) H3 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz5 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz5)
  have hz6 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz7 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (d * x) ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz6, hz7]
  have hp6 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz8 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz9)
  have hp9 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz10 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz10])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩,
      mul_ne_zero (H7) (H2)⟩, hp5.1, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule18_fractional_real : rule18.HoldsF .real := rule18_reduction Laws.real

theorem rule18_fractional_complex : rule18.HoldsF .complex := rule18_reduction Laws.complex

theorem rule13_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule13.conditions rule13.body rule13.result rule13.integrals := by
  refine L.reduction (derivative% rule13) rfl (by decide) fun env hc x hF => ?_
  simp only [rule13, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H8)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp5 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz3)
  have hb1 : (d * x) ^ k1 = d ^ k1 * x ^ k1 := by
    rw [show d * x = d * x by ring, mul_zpow]
  have hp8 := L.shift (v := d * x) (e := m + (k1 : 𝕜)) (r := P.pow (d * x) m * (d ^ k1
      * x ^ k1)) 1 k1 H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H9 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp9 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz4 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 - 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz4])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1
      * 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz4])
  simp only [hp9.2, hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hn4 : d ^ k1 * (m + 1) ≠ 0 := by
    rw [show d ^ k1 * (m + 1) = d ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 H2)) (hn2)
  refine ⟨⟨⟨hp8.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp9.1⟩, hn3⟩, hp4.1,
      hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule13_fractional_real : rule13.HoldsF .real := rule13_reduction Laws.real .real

theorem rule13_fractional_complex : rule13.HoldsF .complex := rule13_reduction Laws.complex .complex

end

end OSR.Rubi.S1_2_3_2

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.S1_2_3_2.rule14_complex : OSR.Rubi.S1_2_3_2.rule14.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule14, OSR.Rubi.S1_2_3_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h3 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_2.rule14_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_2.rule14_fractional_complex : OSR.Rubi.S1_2_3_2.rule14.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule14, OSR.Rubi.S1_2_3_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h3 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_2.rule14_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_2.rule14_fractional_real : OSR.Rubi.S1_2_3_2.rule14.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule14, OSR.Rubi.S1_2_3_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h3 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule14_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_2.rule14_real : OSR.Rubi.S1_2_3_2.rule14.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_2.rule14_nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule14, OSR.Rubi.S1_2_3_2.rule14_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h1 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h3 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h4 := h (.gt (.var "p") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p"))) (.int 1)) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule14])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule14_nondegenerate_real

theorem OSR.Rubi.S1_2_3_2.rule17_fractional_complex : OSR.Rubi.S1_2_3_2.rule17.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_2.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule17, OSR.Rubi.S1_2_3_2.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h4 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h5 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_2.rule17_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_2.rule17_fractional_real : OSR.Rubi.S1_2_3_2.rule17.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_2.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule17, OSR.Rubi.S1_2_3_2.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h4 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h5 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule17_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_2.rule17_real : OSR.Rubi.S1_2_3_2.rule17.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_2.rule17_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule17, OSR.Rubi.S1_2_3_2.rule17_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h4 := h (.int (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h5 := h (.gt (.int (-1)) (.var "p")) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule17])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule17_nondegenerate_real

theorem OSR.Rubi.S1_2_3_2.rule20_fractional_complex : OSR.Rubi.S1_2_3_2.rule20.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule20, OSR.Rubi.S1_2_3_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_2.rule20_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_2.rule20_fractional_real : OSR.Rubi.S1_2_3_2.rule20.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule20, OSR.Rubi.S1_2_3_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule20_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_2.rule20_real : OSR.Rubi.S1_2_3_2.rule20.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_2.rule20_nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule20, OSR.Rubi.S1_2_3_2.rule20_nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule20])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule20_nondegenerate_real

theorem OSR.Rubi.S1_2_3_2.rule22_complex : OSR.Rubi.S1_2_3_2.rule22.Holds .complex :=
  OSR.Calculus.CRule.Holds.complex_of (r := OSR.Rubi.S1_2_3_2.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule22, OSR.Rubi.S1_2_3_2.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_2.rule22_nondegenerate_complex

theorem OSR.Rubi.S1_2_3_2.rule22_fractional_complex : OSR.Rubi.S1_2_3_2.rule22.HoldsF .complex :=
  OSR.Calculus.CRule.HoldsF.complex_of (r := OSR.Rubi.S1_2_3_2.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule22, OSR.Rubi.S1_2_3_2.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    OSR.Rubi.S1_2_3_2.rule22_nondegenerate_fractional_complex

theorem OSR.Rubi.S1_2_3_2.rule22_fractional_real : OSR.Rubi.S1_2_3_2.rule22.HoldsF .real :=
  OSR.Calculus.CRule.HoldsF.real_of (r := OSR.Rubi.S1_2_3_2.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule22, OSR.Rubi.S1_2_3_2.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      norm_num [OSR.FractionalPower.CondF, OSR.FractionalPower.DefinedF, OSR.FractionalPower.evalF, OSR.FractionalPower.PowerExt.real, OSR.FractionalPower.PowerExt.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule22_nondegenerate_fractional_real

theorem OSR.Rubi.S1_2_3_2.rule22_real : OSR.Rubi.S1_2_3_2.rule22.Holds .real :=
  OSR.Calculus.CRule.Holds.real_of (r := OSR.Rubi.S1_2_3_2.rule22_nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [OSR.Rubi.S1_2_3_2.rule22, OSR.Rubi.S1_2_3_2.rule22_nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h2 := h (.int (.var "n")) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [OSR.Rubi.S1_2_3_2.rule22])
      norm_num [OSR.Cond.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Interp.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    OSR.Rubi.S1_2_3_2.rule22_nondegenerate_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi.S1_2_3_2

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  exact ⟨⟨H7, ⟨H8, H9⟩, H10⟩, rfl⟩

theorem rule6_fractional_real : rule6.HoldsF .real := rule6_linear Laws.real

theorem rule6_fractional_complex : rule6.HoldsF .complex := rule6_linear Laws.complex

theorem rule7_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule7, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2
      * k1) = (P.pow x n ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow_ne H6) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift₂ (v := x) (e := m + 2 * n * (k1 : 𝕜)) (r := P.pow x m
      * (P.pow x n ^ k1) ^ 2) 1 (2 * k1) 0 H5 H6
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp5 := L.int_pow (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n
        * b + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H6))
  have hz2 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow_ne H6) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.int_pow (v := c + b * (P.pow x n)⁻¹ + a
      * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X2 at *; field_simp),
          mul_zpow, ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H6))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X4 at *
  field_simp

theorem rule7_fractional_real : rule7.HoldsF .real := rule7_linear Laws.real

theorem rule7_fractional_complex : rule7.HoldsF .complex := rule7_linear Laws.complex

/-- RUBI 1.2.3.2 #35, with b^2 - 4 a c ≥ 0. -/
def rule25_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r35_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.var "n")) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.int 1))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.var "n"))) (.pow (.int 2) (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ge (.var "m") (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202718
  description := "RUBI 1.2.3.2 #35"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#35"

theorem rule25_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule25_nondegenerate.conditions rule25_nondegenerate.body rule25_nondegenerate.result rule25_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule25_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, -, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) = 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  have hn3 : 2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn4 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn6 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  refine ⟨⟨⟨hp4.1, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩, hn4⟩, hp4.1, ⟨(L.root_of_nonneg _ Hg2),
      hp1.1⟩, hn6⟩, ⟨⟨hp3.1, (L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩,
      hp3.1, (L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X4 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + X4 * 2⁻¹ + c * X2 = D1 at *
  generalize eD2 : b * 2⁻¹ + -1 * X4 * 2⁻¹ + c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X4 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule25_nondegenerate_fractional_real : rule25_nondegenerate.HoldsF .real := rule25_nondegenerate_linear Laws.real

theorem rule25_nondegenerate_fractional_complex : rule25_nondegenerate.HoldsF .complex := rule25_nondegenerate_linear Laws.complex

/-- RUBI 1.2.3.2 #36, with b^2 - 4 a c ≥ 0. -/
def rule26_nondegenerate : CRule where
  id := "integration.rubi_1_2_3_2_r36_nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "m", "a", "b", "n", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202719
  description := "RUBI 1.2.3.2 #36"
  provenance := migratedList "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#36"

theorem rule26_nondegenerate_linear [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule26_nondegenerate.conditions rule26_nondegenerate.body rule26_nondegenerate.result rule26_nondegenerate.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule26_nondegenerate, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) = 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  have hn3 : 2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.root_of_nonneg _ Hg2))
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  refine ⟨⟨⟨H7, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩, hn4⟩, H7, ⟨(L.root_of_nonneg _ Hg2), hp1.1⟩,
      hn6⟩, ⟨⟨(L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩,
      (L.root_of_nonneg _ Hg2), (L.root_ne (L.root_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne (L.root_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.root_of_nonneg _ Hg2)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X3 * 2⁻¹ + c * X2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X3 * 2⁻¹ + c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rule26_nondegenerate_fractional_real : rule26_nondegenerate.HoldsF .real := rule26_nondegenerate_linear Laws.real

theorem rule26_nondegenerate_fractional_complex : rule26_nondegenerate.HoldsF .complex := rule26_nondegenerate_linear Laws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule12_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12.conditions rule12.body rule12.result rule12.integrals := by
  refine L.reduction (derivative% rule12) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - k1) = (d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  have hz8 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz8)
  have hp9 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz9 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 - 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1
      * 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  simp only [hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp9.1, ⟨hp1.1, hp2.1⟩, hp12.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩,
      hp1.1⟩, mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn2 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + -1 * 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule12_fractional_real : rule12.HoldsF .real := rule12_reduction Laws.real

theorem rule12_fractional_complex : rule12.HoldsF .complex := rule12_reduction Laws.complex

theorem rule12_listRule8_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule12_listRule8.conditions rule12_listRule8.body
        rule12_listRule8.result rule12_listRule8.integrals := by
  refine L.reduction (derivative% rule12_listRule8) rfl (by decide) fun env hc x hF => ?_
  simp only [rule12_listRule8, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Hg2, Ho1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_shift (n := k1) H4 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H4)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_shift (n := k1) H4 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - k1) = (d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H4 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz7)
  have hz8 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz8)
  have hp9 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz9 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 - 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹ := zpow_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + -1
      * 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a)⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  simp only [hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp9.1, ⟨hp1.1, hp2.1⟩, hp12.1⟩, hp1.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩,
      hp1.1⟩, mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, hp5.1,
      mul_ne_zero (mul_ne_zero (H8) (H2)) (H3)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn2 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + 1 = D2 at *
  generalize eD3 : m + (k1 : 𝕜) * (2 * (k2 : 𝕜) + -1 * 1) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rule12_listRule8_fractional_real : rule12_listRule8.HoldsF .real :=
    rule12_listRule8_reduction Laws.real

theorem rule12_listRule8_fractional_complex : rule12_listRule8.HoldsF .complex :=
    rule12_listRule8_reduction Laws.complex

theorem rule15_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, Ho2, Ho3, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_shift (n := k1) H2 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - k1) = (x ^ k1)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - k1) = (d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * d * ((x ^ k1)⁻¹ * x))) 1 (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp5 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_shift (n := k1) H2 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz6 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb2 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz5, hz6]
  have hp6 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * ((d ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz7 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hz8 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz8)
  have hp9 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz9 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz9])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp10.2, hp11.2, hp12.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * ((k2 : 𝕜) + 1)
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.root_of_pos _ Hg1).2))
        (hn3)
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩,
      hp11.1⟩, hn4⟩, hp5.1, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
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
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, Ho2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (2 * k1 - 1) = (d ^ k1) ^ 2
      * d⁻¹ := zpow_shift (n := k1) H2 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1) ^ 2 * d⁻¹) (2
      * k1 - 1) (H2)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹
      * d := zpow_shift (n := k1) H2 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz5 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H2 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H2)
      (by push_cast; ring) (hz5)
  have hz6 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H2 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz7 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (d * x) ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz6, hz7]
  have hp6 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz8 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz9)
  have hp9 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H7 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz10 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz10])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp10.2, hp11.2, hp12.2]
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show (k1 : 𝕜) * ((k2 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * ((k2 : 𝕜) + 1)
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) ((L.root_of_pos _ Hg1).2))
        (hn3)
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp4.1⟩, hp1.1⟩, ⟨hp1.1, hp2.1⟩,
      hp11.1⟩, hn4⟩, hp5.1, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : (k2 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rule16_fractional_real : rule16.HoldsF .real := rule16_reduction Laws.real .real

theorem rule16_fractional_complex : rule16.HoldsF .complex := rule16_reduction Laws.complex .complex

theorem rule18_listRule14_reduction [CharZero 𝕜] (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule18_listRule14.conditions rule18_listRule14.body
        rule18_listRule14.result rule18_listRule14.integrals := by
  refine L.reduction (derivative% rule18_listRule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18_listRule14, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Ho1, H2, ⟨k2, rfl⟩, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : d ^ (2 * k1 - 1) = (d ^ k1) ^ 2
      * d⁻¹ := zpow_shift (n := k1) H3 2 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp3 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1) ^ 2 * d⁻¹) (2
      * k1 - 1) (H3)
      (by push_cast; ring) (hz2)
  have hz3 : d ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹
      * d := zpow_shift (n := k1) H3 (-2) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : x ^ (1 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) (-2) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (d * x) ^ (1 - 2 * k1) = ((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x) := by
    rw [show d * x = d * x by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * d * (((x ^ k1) ^ 2)⁻¹ * x))) 1 (1 - 2 * k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hz5 : d ^ (2 * k1) = (d ^ k1) ^ 2 := zpow_shift (n := k1) H3 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.int_pow (v := d) (e := 2 * (k1 : 𝕜)) (r := (d ^ k1) ^ 2) (2 * k1) (H3)
      (by push_cast; ring) (hz5)
  have hz6 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) H3 (-2) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz7 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb2 : (d * x) ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz6, hz7]
  have hp6 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜) + 1 + -1) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hz8 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz8)
  have hz9 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz9)
  have hp9 := L.shift (v := d * x) (e := m + -1 * 2 * (k1 : 𝕜)) (r := P.pow (d * x) m
      * (((d ^ k1) ^ 2)⁻¹ * ((x ^ k1) ^ 2)⁻¹)) 1 (-(2 * k1)) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H12 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz10 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz10])
  have hp12 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp9.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp10.1⟩, ⟨⟨⟨⟨hp3.1, hp4.1⟩, ⟨hp1.1, hp2.1⟩, hp11.1⟩,
      mul_ne_zero (H7) (H2)⟩, hp5.1, mul_ne_zero (H7) (H2)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : m + 2 * (k1 : 𝕜) * (k2 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule18_listRule14_fractional_real : rule18_listRule14.HoldsF .real :=
    rule18_listRule14_reduction Laws.real

theorem rule18_listRule14_fractional_complex : rule18_listRule14.HoldsF .complex :=
    rule18_listRule14_reduction Laws.complex

theorem rule19_reduction [CharZero 𝕜] (L : Laws I P) (O : OrderLaws I) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Smooth] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, rfl⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.int_pow (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.int_pow (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp5 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.int_pow (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.int_pow (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hb1 : (d * x) ^ k1 = d ^ k1 * x ^ k1 := by
    rw [show d * x = d * x by ring, mul_zpow]
  have hp8 := L.shift (v := d * x) (e := m + (k1 : 𝕜)) (r := P.pow (d * x) m * (d ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp9 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz4 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz4])
  have hp11 := L.int_pow (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp9.2, hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn2)
  have hn4 : a * d ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * d ^ k1 * (m + 1) = d ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (H3)) (hn2)
  refine ⟨⟨⟨hp8.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp9.1⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp10.1⟩, hn3⟩, hp4.1,
      hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rule19_fractional_real : rule19.HoldsF .real := rule19_reduction Laws.real .real

theorem rule19_fractional_complex : rule19.HoldsF .complex := rule19_reduction Laws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule23_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn, ⟨⟨⟨hc0, h1⟩, -⟩, h2⟩, hr0⟩ := hc
  have hm : P.powDefined x m := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.half_exponent_of H hx hm hn
  have hY2 := L.pow_two_mul hx
  obtain ⟨hz, hZ⟩ := L.alg.combo L.pow 1 (-3) 0 (m + -1 * 3 * n * 2⁻¹) hm hy
    (by push_cast; ring)
  rw [hZ]
  generalize P.pow x m = M at *
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule23_fractional_real : rule23.HoldsF .real := rule23_linear Laws.real
    root_of_not_int_real

theorem rule23_fractional_complex : rule23.HoldsF .complex := rule23_linear Laws.complex
    root_of_not_int_complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule24_linear [CharZero 𝕜] (L : Laws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    AntiderivRecHoldsF I P "x" rule24.conditions rule24.body rule24.result rule24.integrals := by
  refine L.linear (by decide) fun env hc x hF => ?_
  simp only [rule24, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn, ⟨⟨⟨hc0, h1⟩, -⟩, h2⟩, hr0⟩ := hc
  have hm : P.powDefined x m := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.half_exponent_of H hx hm hn
  have hY2 := L.pow_two_mul hx
  obtain ⟨hz, hZ⟩ := L.alg.combo L.pow 1 (-1) 0 (m + -1 * n * 2⁻¹) hm hy
    (by push_cast; ring)
  rw [hZ]
  generalize P.pow x m = M at *
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rule24_fractional_real : rule24.HoldsF .real := rule24_linear Laws.real
    root_of_not_int_real

theorem rule24_fractional_complex : rule24.HoldsF .complex := rule24_linear Laws.complex
    root_of_not_int_complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule27_subst {𝕂 : Type} [RCLike 𝕂] {I : Interp 𝕂} {P : PowerExt I} (L : Laws I P) :
    AntiderivSubstHoldsF I P rule27.x rule27.conditions rule27.body rule27.result rule27.integrals
        rule27.substs := by
  refine antiderivSubstHoldsF_deriv (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hn₂ := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hn := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hm := (L.cond env _).1 (hc _ (List.mem_of_getElem? (i := 4) rfl))
  simp [Dom, val, CondVal] at hn₂ hn hm
  refine ⟨fun _ => -1, fun v => v⁻¹, fun v hF => ?_⟩
  simp only [rule27, L.read] at hF ⊢
  simp [Dom, val, Expr.closed] at hF ⊢
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (2 : 𝕂) * j = ((2 * j : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : -(j : 𝕂) = ((-j : ℤ) : 𝕂) := by push_cast; rfl
  have i3 : -((2 * j : ℤ) : 𝕂) = ((-(2 * j) : ℤ) : 𝕂) := by push_cast; rfl
  have i4 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  simp only [hn₂, hn, hm] at hF ⊢
  simp only [i1, i2, i3, i4, L.pow.pow_int] at hF ⊢
  obtain ⟨k₁, -, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₁
  have hi := inv_ne_zero hv
  simp only [inv_zpow, zpow_neg, inv_inv]
  refine ⟨hasDerivAt_const _ _, hv, ⟨⟨⟨L.pow.int_defined _ _ hi, L.pow.int_defined _ _ hi⟩, k₄⟩,
    L.pow.int_defined _ _ hi, inv_ne_zero (zpow_ne_zero _ hv)⟩, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  rw [zpow_add₀ hv, zpow_ofNat]
  field_simp

theorem rule27_fractional_real : rule27.HoldsF .real := rule27_subst Laws.real

theorem rule27_fractional_complex : rule27.HoldsF .complex := rule27_subst Laws.complex

end

end OSR.Rubi.S1_2_3_2
